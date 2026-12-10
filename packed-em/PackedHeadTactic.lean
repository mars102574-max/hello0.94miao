import PackedBand
import Buthe.StageTwo.HighEndpointTactic

namespace Buthe.StageTwo.PackedBand
open Lean Meta Elab Term Tactic Native Enclosure BSN FastStage2 SharedBand

private def packedName (cn lastN : Nat) : Name :=
  (Name.mkSimple "PackedPackets").str ("C" ++ toString cn ++ "N" ++ toString lastN)

private def frozen (cn lastN : Nat) : Name :=
  (Name.mkSimple "Hello094Band").str ("Head" ++ String.intercalate "_" ([cn,workScale,PackedBand.degree,lastN].map toString))

private meta def readBlocks (cn lastN : Nat) : MetaM (List Block) := do
  let some (.defnInfo info) := (← getEnv).find? ((frozen cn lastN).str "anchors")
    | throwError "missing frozen log table"
  let some logs ← getListLit? info.value | throwError "expected literal log table"
  let mut out := #[]
  let mut first := 1
  for raw in logs do
    let stop := min lastN (first+1+first/64)
    let module := (Name.mkSimple "Hello094Band").str ("C" ++ String.intercalate "_"
      ([cn,den,workScale,PackedBand.degree,first,stop].map toString))
    let values ← readPacketValues (module.str "values")
    let some b := pack ⟨first,stop,values⟩ (← literalFx raw) | throwError "packing bound at {first}"
    out := out.push b
    first := stop
  unless first == lastN do throwError "incomplete frozen band"
  return out.toList

private meta def cExpr (c : CoeffVector) : Expr :=
  mkAppN (mkConst ``CoeffVector.mk) #[natLitShared c.shifted,natLitShared c.absolute,
    natLitShared c.radius,toExpr c.sum]

private meta def bExpr (b : Block) : Expr :=
  mkAppN (mkConst ``Block.mk) #[natLitShared b.first,natLitShared b.stop,fxExpr b.anchor,
    cExpr b.re,cExpr b.im]

elab "pack_band% " cn:num n:num : term => do
  mkListLit (mkConst ``Block) ((← readBlocks cn.getNat n.getNat).map bExpr)

private meta def readPacked (expr : Expr) : MetaM CoeffVector := do
  let #[a,b,c,d] := expr.getAppArgs | throwError "invalid packed coefficient"
  let some a ← getNatValue? a | throwError "invalid shift"
  let some b ← getNatValue? b | throwError "invalid amplitude"
  let some c ← getNatValue? c | throwError "invalid radius"
  let some d ← getIntValue? d | throwError "invalid signed sum"
  return ⟨a,b,c,d⟩

private meta def fromBundle (cn lastN : Nat) : MetaM (List Block) := do
  let some (.defnInfo info) := (← getEnv).find? ((packedName cn lastN).str "blocks")
    | throwError "missing checked packed band"
  let some raw ← getListLit? info.value | throwError "expected literal blocks"
  raw.toList.mapM fun item => do
    let #[f,s,a,x,y] := item.getAppArgs | throwError "bad block"
    let some f ← getNatValue? f | throwError "invalid start"
    let some s ← getNatValue? s | throwError "invalid stop"
    return ⟨f,s,← literalFx a,← readPacked x,← readPacked y⟩

private meta def rectExpr (r : Rect) := mkAppM ``Prod.mk #[fxExpr r.1,fxExpr r.2]

private meta def headNamed (p n : Nat) (r : Rect) (h : Expr) : MetaM CNamed := do
  let (x,y) := project workScale r
  let lit (v : Encl) := mkAppN (mkConst ``Encl.mk) #[toExpr v.neg,natLitShared v.cn,
    natLitShared v.cd,natLitShared v.rn,natLitShared v.rd]
  let near (v : Encl) : RNear := {x := default, proof := default, neg := v.neg, cn := v.cn, cd := v.cd, rn := v.rn, rd := v.rd}
  let xy ← mkAppM ``Prod.mk #[lit x,lit y]
  let proof := mkAppN (mkConst ``enclosure) #[natLitShared p,natLitShared n,← rectExpr r,
    lit x,lit y,h,← mkEqRefl xy]
  let t := sfracExpr false p den
  let s ← mkSNamed t (mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) t) false p den
  let named ← mkCNamed (mkApp2 (mkConst ``headSumC) s.z (natLitShared n)) proof (near x) (near y)
  let eqn := mkApp2 (mkConst ``head_sum_c_eq) s.z (natLitShared n)
  cnamedOfEq (← lemmaLhs eqn) eqn named

declare_syntax_cat packedHeadRow
syntax "(" num "," num "," num "," num "," num ")" : packedHeadRow

/-- Bind both ends to exact frozen numerators, then use the unmodified rational EM tail. -/
elab "q80_packed_pairs " boxes:term " => " "[" specs:packedHeadRow,* "]" : tactic => do
  let target ← Elab.Term.elabTerm boxes (some (mkApp (mkConst ``List [1]) (mkConst ``Bracket)))
  let mut pairs := #[]
  let mut proofs := #[]
  let mut cache : Std.HashMap (Nat × Nat) (List Block) := {}
  for spec in specs.getElems do
    let `(packedHeadRow| ($lo:num, $hi:num, $cn:num, $m:num, $n:num)) := spec | throwError "invalid row"
    let (lo,hi,cn,m,n) := (lo.getNat,hi.getNat,cn.getNat,m.getNat,n.getNat)
    let blocks ← match cache.get? (cn,n) with
      | some bs => pure bs
      | none => fromBundle cn n
    cache := cache.insert (cn,n) blocks
    let some (a,b) := checkPair cn lo hi blocks | throwError "packed evaluation failed at {lo}"
    let bundle := frozen cn n
    let packed := packedName cn n
    let mut h := mkAppN (mkConst ``checked) #[natLitShared cn,natLitShared lo,natLitShared hi,natLitShared n,
      mkConst (bundle.str "blocks"),mkConst (bundle.str "anchors"),mkConst (packed.str "blocks"),
      ← rectExpr a,← rectExpr b,mkConst (bundle.str "valid"),mkConst (bundle.str "anchors_ok"),
      mkConst (packed.str "prepared")]
    for _ in [:2] do
      let .forallE _ t _ _ ← whnf (← inferType h) | throwError "invalid band width"
      h := mkApp h (← mkDecideProof t)
    let result ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[← rectExpr a,← rectExpr b]]
    let .forallE _ check _ _ ← whnf (← inferType h) | throwError "missing paired arithmetic check"
    let verified ← mkAuxLemma [] check (← mkEqRefl result)
    h := mkApp h (mkConst verified)
    let shared ← mkAuxLemma [] (← inferType h) h
    let lh ← headNamed lo n a (← mkAppM ``And.left #[mkConst shared])
    let rh ← headNamed hi n b (← mkAppM ``And.right #[mkConst shared])
    let (l,hl,ls) ← HighEndpoint.endpointWithHead lo den m n (10^70) lh
    let (r,hr,rs) ← HighEndpoint.endpointWithHead hi den m n (10^70) rh
    if ls == rs then throwError "equal certified signs at {lo},{hi}"
    pairs := pairs.push (← mkAppM ``Prod.mk #[l,r])
    proofs := proofs.push (hl,hr)
  HighEndpoint.finishRows target pairs proofs

end Buthe.StageTwo.PackedBand
