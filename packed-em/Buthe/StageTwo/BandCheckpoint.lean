import Buthe.StageTwo.BandTactic

namespace Buthe.StageTwo.SharedBand
open Lean Meta Elab BSN Native

private meta def literalVector (xs : List Rect) : MetaM Expr := do
  let rt := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Fx) (mkConst ``Fx)
  mkListLit rt (xs.map (fun (a,b) =>
    mkAppN (mkConst ``Prod.mk [.zero,.zero]) #[mkConst ``Fx,mkConst ``Fx,fxExpr a,fxExpr b]))

/-- A closed kernel equality is small when it computes a short frequency interval.
Larger intervals are joined using merge_good; only the 48 moment enclosures from
each child are unfolded during a join. All children retain the original anchor. -/
private meta partial def checkpointRange (cn cd W K anchor start len : Nat) :
    MetaM (List Rect × Expr) := do
  let params := #[cn, cd, W, K, anchor, start, len].map natLitShared
  let (values, proof) ← if len ≤ 8 then do
      let some xs := packet cn cd W K anchor start len
        | throwError "failed to enclose frequencies starting at {start}"
      let v ← literalVector xs
      let h := mkAppN (mkConst ``packet_sound) (params ++ #[v,
        ← mkDecideProof (← mkLT (toExpr 0) (toExpr cd)),
        ← mkDecideProof (← mkLT (toExpr 0) (toExpr start)),
        ← mkEqRefl (← mkAppM ``Option.some #[v])])
      pure (xs,h)
    else do
      let n := len / 2
      let (left, hl) ← checkpointRange cn cd W K anchor start n
      let (right, hr) ← checkpointRange cn cd W K anchor (start+n) (len-n)
      let xs := left.zipWith (fun (a b : Rect) => (a.1.add b.1, a.2.add b.2)) right
      let h ← mkAppM ``merge_good #[hl,hr]
      pure (xs,h)
  let literal ← literalVector values
  let v ← mkAuxDefinitionFor (← mkAuxDeclName `momentData) literal (compile := false)
  let ty := mkAppN (mkConst ``PacketGood) (params.push v)
  let name ← mkAuxLemma [] ty proof (kind? := some `momentBlock)
  return (values, mkConst name)
/-- Emit the proof for the same centre, scale and logarithmic anchor as band_values%. -/
elab "band_checkpoint% " cn:num cd:num W:num K:num lo:num hi:num : term => do
  unless 0 < cd.getNat && 0 < lo.getNat && lo.getNat < hi.getNat do
    throwError "expected a nonempty positive frequency range"
  let (_, h) ← checkpointRange cn.getNat cd.getNat W.getNat K.getNat
    lo.getNat lo.getNat (hi.getNat-lo.getNat)
  return h

/-- Compute a bounded portion of the moments using the full band's anchor. -/
elab "band_range_values% " cn:num cd:num W:num K:num anchor:num lo:num hi:num : term => do
  let some xs := packet cn.getNat cd.getNat W.getNat K.getNat anchor.getNat
    lo.getNat (hi.getNat-lo.getNat) | throwError "invalid coefficient interval"
  literalVector xs

elab "band_range_checkpoint% " cn:num cd:num W:num K:num anchor:num lo:num hi:num : term => do
  unless 0 < cd.getNat && 0 < anchor.getNat && 0 < lo.getNat && lo.getNat < hi.getNat do
    throwError "expected positive frequency indices and a nonempty interval"
  let (_, h) ← checkpointRange cn.getNat cd.getNat W.getNat K.getNat
    anchor.getNat lo.getNat (hi.getNat-lo.getNat)
  return h

/-- Join two literal moment vectors as an importable literal. With merge_good
the kernel checks the join against the soundness proofs of both children. -/
elab "band_join_values% " a:ident b:ident : term => do
  let left ← Term.elabTerm a none
  let right ← Term.elabTerm b none
  let some ln := left.constName? | throwErrorAt a "expected a named moment vector"
  let some rn := right.constName? | throwErrorAt b "expected a named moment vector"
  let xs ← readPacketValues ln
  let ys ← readPacketValues rn
  unless xs.length == ys.length do throwError "incompatible moment orders"
  literalVector (xs.zipWith (fun (x y : Rect) => (x.1.add y.1, x.2.add y.2)) ys)

end Buthe.StageTwo.SharedBand
