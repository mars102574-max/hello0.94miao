import Buthe.StageTwo.BandHead
import Buthe.StageTwo.BandTactic

namespace Buthe.StageTwo.SharedBand
open Lean Meta Elab Native Enclosure BSN

private def bundleName (center W K N : Nat) : Name :=
  (Name.mkSimple "Hello094Band").str ("Head" ++ String.intercalate "_" ([center,W,K,N].map toString))

private def blockName (center den W K first stop : Nat) : Name :=
  (Name.mkSimple "Hello094Band").str ("C" ++ String.intercalate "_" ([center,den,W,K,first,stop].map toString))

structure PreparedBand where
  bundle : Name
  denominator : Nat
  blocks : Array (BlockSpec × Fx)
  anchors : Expr
  checkedLogs : Name

abbrev BandCache := IO.Ref (Option PreparedBand)

register_option hello094.headPageSize : Nat := {
  defValue := 12
  descr := "Frequency blocks per kernel-checked partial sum (0 checks the whole sum at once)."
}

private meta def rectangleExpr (r : Rect) : MetaM Expr :=
  mkAppM ``Prod.mk #[fxExpr r.1, fxExpr r.2]

private meta def checkedPages (W K page : Nat) (off weights specs anchors : Expr)
    (sums : Array Rect) (x y xy : Expr) : MetaM Expr := do
  let w := natLitShared W
  let k := natLitShared K
  let n := natLitShared page
  let mut ss := specs
  let mut logs := anchors
  let initial ← rectangleExpr (Fx.zero, Fx.zero)
  let mut acc := initial
  let mut steps := #[]
  let final ← rectangleExpr sums.back!
  let mut proof := default
  for i in [:sums.size] do
    let mid ← rectangleExpr sums[i]!
    let last := i + 1 == sums.size
    let blocks ← if last then pure ss else mkAppM ``List.take #[n, ss]
    let as ← if last then pure logs else mkAppM ``List.take #[n, logs]
    let rhs ← mkAppM ``Option.some #[mid]
    let lhs := mkAppN (mkConst ``headPrepared) #[w, k, off, weights, acc, blocks, as]
    let checked ← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs)
    if last then
      proof := mkConst checked
    else
      steps := steps.push (mkAppN (mkConst ``headPrepared_page)
        #[w, k, n, off, weights, acc, mid, final, ss, logs, mkConst checked])
      ss ← mkAppM ``List.drop #[n, ss]
      logs ← mkAppM ``List.drop #[n, logs]
      acc := mid
  for f in steps.reverse do proof := mkApp f proof
  let result := mkAppN (mkConst ``headPrepared) #[w, k, off, weights, initial, specs, anchors]
  return mkAppN (mkConst ``headPrepared_project) #[w, result, final, x, y, proof, ← mkEqRefl xy]

private meta def prepareBand? (cache : BandCache) (center den W K N : Nat) :
    MetaM (Option PreparedBand) := do
  let env ← getEnv
  let name := bundleName center W K N
  unless env.contains (name.str "valid") do return none
  if let some p ← cache.get then
    -- A failed precision trial can roll back its local log certificate.
    if p.bundle == name && p.denominator == den && env.contains p.checkedLogs then return some p
  let specs := mkConst (name.str "blocks")
  let publishedLogs := name.str "anchors_ok"
  let frozen ← if env.contains publishedLogs then do
      let some (.defnInfo info) := env.find? (name.str "anchors")
        | throwError "missing published logarithms for {name}"
      let some es ← getListLit? info.value | throwError "expected literal log vector for {name}"
      pure (some (← es.mapM literalFx))
    else pure none
  let mut blocks := #[]
  let mut start := 1
  while start < N do
    let stop := min N (start+1+start/64)
    let n := (blockName center den W K start stop).str "values"
    let some a := (match frozen with
      | some as => as[blocks.size]?
      | none => logAnchor W start) | throwError "missing log anchor at frequency {start}"
    blocks := blocks.push (⟨start, stop, ← readPacketValues n⟩, a)
    start := stop
  let (anchors, logs) ← match frozen with
    | some as => do
      unless as.size == blocks.size do throwError "wrong number of log anchors for {name}"
      pure (mkConst (name.str "anchors"), publishedLogs)
    | none => do
      let raw ← mkListLit (mkConst ``Fx) (blocks.toList.map fun (_, a) => fxExpr a)
      let anchors ← mkAuxDefinitionFor (← mkAuxDeclName `logAnchors) raw (compile := false)
      let rhs ← mkAppM ``Option.some #[anchors]
      let eqn ← mkEq (mkApp2 (mkConst ``bandAnchors) (natLitShared W) specs) rhs
      let logs ← mkAuxLemma [] eqn (← mkEqRefl rhs)
      pure (anchors, logs)
  let p := {bundle := name, denominator := den, blocks, anchors, checkedLogs := logs : PreparedBand}
  cache.set (some p)
  return some p

/-- Reuse the decoded coefficients and the checked log vector for every endpoint in the band. -/
meta def aggregateHead? (point center den W K N : Nat) (cache? : Option BandCache := none) :
    MetaM (Option CNamed) := do
  let cache ← match cache? with
    | some cache => pure cache
    | none => IO.mkRef none
  let some p ← prepareBand? cache center den W K N | return none
  let off := offsetAt point center den W
  let weights := sharedWeights (dyadic W) off K
  let page := hello094.headPageSize.get (← getOptions)
  let mut sums := #[]
  let mut total : Rect := (Fx.zero, Fx.zero)
  for (block, a) in p.blocks, i in [1:p.blocks.size+1] do
    let some next := replayPrepared W block.first block.stop K off a weights block.values
      | throwError "failed to evaluate shared polynomial"
    total := (total.1.add next.1, total.2.add next.2)
    if page > 0 && (i % page == 0 || i == p.blocks.size) then sums := sums.push total
  let (x,y) := project W total
  let lit (v : Encl) := mkAppN (mkConst ``Encl.mk) #[toExpr v.neg, natLitShared v.cn, natLitShared v.cd, natLitShared v.rn, natLitShared v.rd]
  let near (v : Encl) : RNear := { x := default, proof := default, neg := v.neg, cn := v.cn, cd := v.cd, rn := v.rn, rd := v.rd }
  let ws ← mkListLit (mkConst ``Fx) (weights.map fxExpr)
  let mut pr := mkAppN (mkConst ``head_prepared_checked)
    (([point,center,den,W,K,N].map natLitShared).toArray ++ #[mkConst (p.bundle.str "blocks"),
      p.anchors, ws, lit x, lit y, mkConst (p.bundle.str "valid"), mkConst p.checkedLogs, ← mkEqRefl ws])
  for _ in [:3] do
    let .forallE _ check _ _ ← whnf (← inferType pr) | throwError "invalid frequency-head side condition"
    pr := mkApp pr (← mkDecideProof check)
  let xy ← mkAppM ``Prod.mk #[lit x,lit y]
  let checked ←
    if sums.size ≤ 1 then mkEqRefl (← mkAppM ``Option.some #[xy])
    else
      let offExpr := mkAppN (mkConst ``offsetAt) ([point, center, den, W].map natLitShared).toArray
      checkedPages W K page offExpr ws (mkConst (p.bundle.str "blocks")) p.anchors sums (lit x) (lit y) xy
  pr := mkApp pr checked
  let t := sfracExpr false point den
  let ht := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t
  let z ← mkSNamed t ht false point den
  let head := mkApp2 (mkConst ``headSumC) z.z (natLitShared N)
  let result ← mkCNamed head pr (near x) (near y)
  let eqn := mkApp2 (mkConst ``head_sum_c_eq) z.z (natLitShared N)
  return some (← cnamedOfEq (← lemmaLhs eqn) eqn result)

end Buthe.StageTwo.SharedBand

