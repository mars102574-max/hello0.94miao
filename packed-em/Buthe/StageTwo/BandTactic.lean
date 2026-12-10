import Buthe.StageTwo.BandPacket
import Zeta.Certificate.Named

namespace Buthe.StageTwo.SharedBand

open Lean Meta Elab Tactic Native BSN Enclosure

meta def fxExpr (v : Fx) : Expr :=
  mkAppN (mkConst ``Fx.mk) #[toExpr v.c, natLitShared v.r, natLitShared v.m]

private meta def literal (v : Encl) : Expr :=
  mkAppN (mkConst ``Encl.mk) #[toExpr v.neg, natLitShared v.cn, natLitShared v.cd,
    natLitShared v.rn, natLitShared v.rd]

private meta def near (e : Encl) : RNear :=
  { x := default, proof := default, neg := e.neg, cn := e.cn, cd := e.cd, rn := e.rn, rd := e.rd }

private structure PacketRef where
  values : List Rect
  proof : Expr
  literal : Expr

private initialize bandPackets : IO.Ref (Std.HashMap (List Nat) PacketRef) ← IO.mkRef {}

register_option hello094.requireBandPackets : Bool := {
  defValue := false
  descr := "Require an imported coefficient certificate for every frequency block."
}

private def publishedName (key : List Nat) : Name :=
  (Name.mkSimple "Hello094Band").str ("C" ++ String.intercalate "_" (key.map toString))

private meta def vectorExpr (values : List Rect) : MetaM Expr := do
  let rt := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Fx) (mkConst ``Fx)
  mkListLit rt (values.map fun (a,b) =>
    mkAppN (mkConst ``Prod.mk [.zero,.zero]) #[mkConst ``Fx,mkConst ``Fx,fxExpr a,fxExpr b])

meta def literalFx (e : Expr) : MetaM Fx := do
  let_expr Native.Fx.mk c r m := e | throwError "invalid coefficient encoding"
  let cv ← match c.getAppFn.constName? with
    | some ``Int.ofNat => pure ((← getNatValue? c.appArg!).map Int.ofNat)
    | some ``Int.negSucc => pure ((← getNatValue? c.appArg!).map Int.negSucc)
    | _ => getIntValue? c
  let some cn := cv | throwError "invalid fixed-point centre"
  let some rn ← getNatValue? r | throwError "invalid fixed-point radius"
  let some mn ← getNatValue? m | throwError "invalid fixed-point magnitude"
  return ⟨cn,rn,mn⟩

/-- Emit a flat literal list even for large partitions, so workers decode it in one pass. -/
elab "band_logs% " scale:num " cutoff " cutoff:num : term => do
  let mut first := 1
  let mut xs := #[]
  while first < cutoff.getNat do
    let some a := logAnchor scale.getNat first | throwError "invalid log anchor at {first}"
    xs := xs.push (fxExpr a)
    first := min cutoff.getNat (first + 1 + first / 64)
  mkListLit (mkConst ``Fx) xs.toList

meta def readPacketValues (vec : Name) : MetaM (List Rect) := do
  let env ← getEnv
  let some (.defnInfo decl) := env.find? vec | throwError "missing coefficient vector {vec}"
  let some es ← getListLit? decl.value | throwError "expected literal coefficient vector {vec}"
  es.toList.mapM fun e => do
    let_expr Prod.mk _ _ re im := e | throwError "invalid coefficient pair in {vec}"
    return (← literalFx re, ← literalFx im)

/-- A literal vector is compiled once into its own module. Its checked theorem is
    imported by each endpoint process. Unfold only the vector of integers. -/
private meta def importedPacket (key : List Nat) : MetaM (Option PacketRef) := do
  let base := publishedName key
  let vec := base.str "values"
  let proof := base.str "valid"
  unless (← getEnv).contains proof do return none
  return some ⟨← readPacketValues vec, mkConst proof, mkConst vec⟩

/-- Emit the canonical data for a named coefficient theorem. The producer also
    proves `packet ... = some values` in the kernel. -/
elab "band_values% " center:num den:num W:num K:num first:num stop:num : term => do
  let a := first.getNat
  let b := stop.getNat
  unless 0 < den.getNat && 0 < a && a < b do throwError "invalid coefficient block"
  let some values := packet center.getNat den.getNat W.getNat K.getNat a a (b-a)
    | throwError "could not enclose coefficient block [{a},{b})"
  vectorExpr values

elab "band_sound% " vector:ident cn:num den:num W:num K:num first:num stop:num : term => do
  let cs ← Elab.Term.elabTerm vector none
  let a := first.getNat
  let args := #[cn.getNat,den.getNat,W.getNat,K.getNat,a,a,stop.getNat-a].map natLitShared
  return mkAppN (mkConst ``packet_sound) (args ++ #[cs,
    ← mkDecideProof (← mkLT (toExpr 0) (toExpr den.getNat)),
    ← mkDecideProof (← mkLT (toExpr 0) (toExpr a)),
    ← mkEqRefl (← mkAppM ``Option.some #[cs])])

private meta def getPacket (center den W K first stop : Nat) : MetaM PacketRef := do
  let key := [center,den,W,K,first,stop]
  let required := hello094.requireBandPackets.get (← getOptions)
  if let some v := (← bandPackets.get).get? key then
    if let some name := v.proof.constName? then
      if (← getEnv).contains name && (!required || (Name.mkSimple "Hello094Band").isPrefixOf name) then
        return v
  if let some p ← importedPacket key then
    bandPackets.modify (·.insert key p)
    return p
  if required then
    throwError "missing coefficient certificate at centre {center}, scale {W}, frequencies [{first},{stop})"
  let len := stop-first
  let some values := packet center den W K first first len
    | throwError "could not enclose shared coefficients for frequencies [{first}, {stop})"
  let vector ← vectorExpr values
  let cs ← mkAuxDefinitionFor (← mkAuxDeclName `bandVector) vector (compile := false)
  let args := #[center,den,W,K,first,first,len].map natLitShared
  let typ := mkAppN (mkConst ``PacketGood) (args.push cs)
  let pf := mkAppN (mkConst ``packet_sound) (args ++ #[cs, ← mkDecideProof (← mkLT (toExpr 0) (toExpr den)),
    ← mkDecideProof (← mkLT (toExpr 0) (toExpr first)), ← mkEqRefl (← mkAppM ``Option.some #[cs])])
  let name ← mkAuxLemma [] typ pf (kind? := some `bandCoefficients)
  let result := {values, proof := mkConst name, literal := cs : PacketRef}
  bandPackets.modify (·.insert key result)
  return result

meta def blockEnclosure (point center den W K first stop : Nat) : MetaM CNamed := do
  let p ← getPacket center den W K first stop
  let some v := replay W first stop K (offsetAt point center den W) p.values
    | throwError "could not evaluate the shared polynomial"
  let (x,y) := project W v
  let mut pf := mkAppN (mkConst ``checked)
    ((#[point,center,den,W,first,stop,K].map natLitShared) ++ #[p.literal,literal x,literal y,p.proof])
  for _ in [:6] do
    let .forallE _ goal _ _ ← whnf (← inferType pf) | throwError "invalid coefficient side condition"
    pf := mkApp pf (← mkDecideProof goal)
  let pair ← mkAppM ``Prod.mk #[literal x,literal y]
  pf := mkApp pf (← mkEqRefl (← mkAppM ``Option.some #[pair]))
  let t := sfracExpr false point den
  let ht := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t
  let s ← mkSNamed t ht false point den
  let z := mkApp3 (mkConst ``dirichletBlockValue) s.z (natLitShared first) (natLitShared (stop-first))
  cnamedCheckpoint (← mkCNamed z pf (near x) (near y))

/-- Sum a frequency partition with a common height centre and constant cutoff.
    All endpoints in this height band reference the same coefficient proofs. -/
meta def headEnclosure (point center den W K N : Nat) : MetaM CNamed := do
  let t := sfracExpr false point den
  let ht := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t
  let s ← mkSNamed t ht false point den
  let mut head ← cnamedConst (mkApp (mkConst ``head_sum_c_base) s.z) false 0 1 false 0 1
  let mut first := 1
  while first < N do
    let stop := min N (first+1+first/64)
    let block ← blockEnclosure point center den W K first stop
    let join := mkAppN (mkConst ``head_add_block)
      #[s.z,natLitShared first,natLitShared (stop-first),natLitShared stop,BSN.reflBoolTrue,BSN.reflBoolTrue]
    head ← cnamedCheckpoint (← cnamedOfEq (mkApp2 (mkConst ``headSumC) s.z (natLitShared stop))
      join (← cAddNamed head block))
    first := stop
  let eqn := mkApp2 (mkConst ``head_sum_c_eq) s.z (natLitShared N)
  cnamedOfEq (← lemmaLhs eqn) eqn head

/-- Emit the closed, kernel-checked rectangle for one real frequency block.
    This is also the small-step entry point for replay and profiling. -/
elab "band_block% " point:num center:num den:num scale:num order:num first:num stop:num : term => do
  return (← blockEnclosure point.getNat center.getNat den.getNat scale.getNat
    order.getNat first.getNat stop.getNat).proof

end Buthe.StageTwo.SharedBand
