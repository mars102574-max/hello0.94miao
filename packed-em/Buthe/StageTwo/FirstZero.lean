import Buthe.StageTwo.EMFirstLeaf
import Buthe.StageTwo.ThetaEvaluation

namespace Buthe.StageTwo.FirstZero

open Buthe.HardyZero ThetaEvaluation

/-- The open Q80 bracket selected for the first positive zero candidate. -/
def lower : ℚ := (EMLeaf.firstLeft : ℚ) / 2^80
def upper : ℚ := (EMLeaf.firstRight : ℚ) / 2^80

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem lower_numeric : estimate lower < -(1/10^32) := by
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem upper_numeric : (1/10^32 : ℚ) < estimate upper := by
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem lower_primitive : primitiveSizeOK lower := by
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem upper_primitive : primitiveSizeOK upper := by
  decide +kernel

theorem signs : hardyZ (lower : ℝ) < 0 ∧ 0 < hardyZ (upper : ℝ) := by
  have errorL := estimate_error lower (by norm_num [lower, EMLeaf.firstLeft])
    (by norm_num [lower, EMLeaf.firstLeft]) lower_primitive
  have errorR := estimate_error upper (by norm_num [upper, EMLeaf.firstRight])
    (by norm_num [upper, EMLeaf.firstRight]) upper_primitive
  have ln : (estimate lower : ℝ) < -(1/10^32) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr lower_numeric
  have rp : (1/10^32 : ℝ) < (estimate upper : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr upper_numeric
  have den (t : ℝ) : 0 < ‖Complex.Gammaℝ (line t)‖ :=
    norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num [line]))
  constructor
  · change (completedRiemannZeta (line (lower : ℝ))).re / _ < 0
    exact div_neg_of_neg_of_pos (by linarith [(abs_le.mp errorL).2]) (den _)
  · change 0 < (completedRiemannZeta (line (upper : ℝ))).re / _
    exact div_pos (by linarith [(abs_le.mp errorR).1]) (den _)

/-- There is a classical zeta zero on the critical line inside the two
    specified Q80 endpoints. The same complex point satisfies both bounds. -/
theorem exists_zero_in_bracket :
    ∃ z : ℂ, z.re = 1/2 ∧ (lower : ℝ) < z.im ∧ z.im < (upper : ℝ) ∧ riemannZeta z = 0 := by
  have ordered : lower < upper := by decide +kernel
  have pos : 0 ≤ lower := by decide +kernel
  obtain ⟨z, hz, hlo, hhi, _, hζ⟩ := exists_zero_of_signs ordered pos (Or.inl signs)
  exact ⟨z, hz, hlo, hhi, hζ⟩

end Buthe.StageTwo.FirstZero
