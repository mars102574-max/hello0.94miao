import Native.RiemannSiegel

namespace Buthe.StageTwo.HighEndpoint

open Native Enclosure

/-- Rotate the two certified components on one integer grid. The constant table
    is independent of the height and is shared by the endpoints at this precision. -/
def rotatedValue (tn td W : ℕ) (x y : Encl) : Option Encl := do
  let Q := dyadic W
  let tab := termTable 0 W
  let halfPi ← tab.H
  let logPi ← tab.logPiF
  let angle ← thetaF tn td W Q (thetaConsts tn td) halfPi logPi
  let cs ← Fx.cosSin Q halfPi angle
  let re ← Fx.ofEncl Q x
  let im ← Fx.ofEncl Q y
  return ((Fx.mulExact Q cs.1 re).sub (Fx.mulExact Q cs.2 im)).toEncl Q

theorem rotatedValue_sound (tn td W : ℕ) (x y v : Encl) (re im : ℝ)
    (hx : x.Encloses re) (hy : y.Encloses im)
    (check : rotatedValue tn td W x y = some v) :
    let angle := riemannSiegelThetaApproximant 2 0 (sfrac false tn td)
    v.Encloses (Real.cos angle * re - Real.sin angle * im) := by
  obtain ⟨halfPi, hH, logPi, hL, angle, ht, cs, hcs, r, hr, i, hi, rfl⟩ := by
    simpa only [rotatedValue, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using check
  have tab := termTable_valid 0 W
  have q := dyadic_pos W
  have phase := thetaF_encloses q (tab.H halfPi hH) (tab.logPiF logPi hL) ht
  obtain ⟨hc, hs⟩ := Fx.cosSin_encloses q (tab.H halfPi hH) phase hcs
  exact Fx.toEncl_encloses (Fx.sub_encloses
    (Fx.mulExact_encloses q hc (Fx.ofEncl_encloses q hx hr))
    (Fx.mulExact_encloses q hs (Fx.ofEncl_encloses q hy hi)))

end Buthe.StageTwo.HighEndpoint
