import Lean
import Native.RiemannSiegel

namespace Buthe.StageTwo.SharedBand
open Native

private def usualScale : Nat := 1024 * 10^70
private def halfPi : Fx :=
  ((Fx.ofEncl (dyadic usualScale) piEncl).map (Fx.divNat 2)).getD Fx.zero

/- Freeze the 103 Taylor values as literals. Kernel reductions at different
   frequencies and heights all read this table without rebuilding the series. -/
open Lean Meta Elab Term in
elab "band_rotation_table%" : term => do
  let w := 1024 * 10^70
  let q := dyadic w
  let some h := (Fx.ofEncl q piEncl).map (Fx.divNat 2) | throwError "invalid pi enclosure"
  let fx (v : Fx) := mkAppN (mkConst ``Fx.mk) #[toExpr v.c, mkNatLit v.r, mkNatLit v.m]
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Fx) (mkConst ``Fx)
  let vals ← (Fx.trigTable q h).toList.mapM fun v => do
    match v with
    | none => throwError "missing rotation-table entry"
    | some (c,s) => mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fx c, fx s]]
  mkArrayLit (mkApp (mkConst ``Option [.zero]) pair) vals

private def angles : Array (Option (Fx × Fx)) := band_rotation_table%

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem angles_valid : Fx.TableValid (dyadic usualScale) angles := by
  have h : (Fx.ofEncl (dyadic usualScale) piEncl).map (Fx.divNat 2) = some halfPi := by rfl
  have eq : angles = Fx.trigTable (dyadic usualScale) halfPi := by with_unfolding_all rfl
  exact eq ▸ Fx.trigTable_valid (dyadic_pos usualScale) (halfPi_encloses h)

def batchCosSin (W : Nat) (H X : Fx) : Option (Fx × Fx) :=
  if W = usualScale then Fx.cosSinT (dyadic W) H angles X else Fx.cosSin (dyadic W) H X

theorem batchCosSin_sound {W : Nat} {H X : Fx} {x : ℝ} {cs : Fx × Fx}
    (hH : H.Encloses (dyadic W) (Real.pi / 2)) (hx : X.Encloses (dyadic W) x)
    (h : batchCosSin W H X = some cs) :
    cs.1.Encloses (dyadic W) (Real.cos x) ∧ cs.2.Encloses (dyadic W) (Real.sin x) := by
  unfold batchCosSin at h
  split at h
  · rename_i hw
    subst W
    exact Fx.cosSinT_encloses (dyadic_pos _) hH angles_valid hx h
  · exact Fx.cosSin_encloses (dyadic_pos _) hH hx h

end Buthe.StageTwo.SharedBand
