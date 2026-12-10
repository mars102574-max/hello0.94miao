import Buthe.StageTwo.BatchReplay

/-! Relate the real function sampled on Platt's FFT grid to the classical
critical-line zeta function used by the stage-three certificate. -/

namespace Buthe.StageTwo.PlattGrid

open Complex Enclosure ZetaWindow

/-- The normalization evaluated by FLINT's `acb_dirichlet_platt_scaled_lambda`. -/
noncomputable def scaledLambda (t : ℝ) : ℝ :=
  Real.exp (Real.pi * t / 4) *
    (((Real.pi : ℂ) ^ (-(I * (t : ℂ) / 2))) *
      Gamma (1/4 + I * ((t : ℂ)/2)) * riemannZeta (1/2 + I*(t : ℂ))).re

private theorem exp_parts (z : ℂ) (a : ℝ) :
    exp (-(I * (a : ℂ))) * exp z =
      (Real.exp z.re : ℂ) * exp (I * ((z.im - a : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  linear_combination -(Complex.re_add_im z)

theorem scaledLambda_eq (t : ℝ) (ht : 0 ≤ t) :
    scaledLambda t = Real.exp (Real.pi*t/4) *
      Real.exp (logGamma (1/4 + I*((t : ℂ)/2))).re * Zeta.hardyZ t := by
  let w : ℂ := 1/4 + I*((t : ℂ)/2)
  have hw : 0 < w.re := by simp [w]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have power : (Real.pi : ℂ)^(-(I*(t : ℂ)/2)) =
      exp (-(I * ((t/2*Real.log Real.pi : ℝ) : ℂ))) := by
    rw [cpow_def_of_ne_zero hp, ← ofReal_log Real.pi_pos.le]
    apply congrArg Complex.exp
    push_cast
    ring
  have split : (Real.pi : ℂ)^(-(I*(t : ℂ)/2)) * Gamma w =
      (Real.exp (logGamma w).re : ℂ) * exp (I * (riemannSiegelTheta t : ℂ)) := by
    rw [power, ← cexp_logGamma hw, exp_parts, riemannSiegelTheta_eq_im_logGamma ht]
  unfold scaledLambda Zeta.hardyZ
  rw [split, mul_assoc (Real.exp (logGamma w).re : ℂ), Complex.re_ofReal_mul, mul_assoc]

/-- Strict opposite signs for the scaled function imply a true critical-line
zero inside the two exact issued numerators. -/
theorem hasZero {lo hi : ℕ} (ord : lo ≤ hi)
    (signs : scaledLambda (sfrac false lo (2^80)) *
      scaledLambda (sfrac false hi (2^80)) < 0) : HasZero ⟨lo, hi⟩ := by
  apply HighEndpoint.hasZero_of_grid_signs lo hi (Nat.ble_eq.mpr ord)
  have nonneg (n : ℕ) : 0 ≤ sfrac false n (2^80) := by rw [sfrac_false_div]; positivity
  rw [scaledLambda_eq _ (nonneg lo), scaledLambda_eq _ (nonneg hi)] at signs
  contrapose! signs
  rw [mul_mul_mul_comm]
  exact mul_nonneg (by positivity) signs

end Buthe.StageTwo.PlattGrid
