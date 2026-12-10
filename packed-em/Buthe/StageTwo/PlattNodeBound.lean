import Buthe.StageTwo.PlattSampleBound

namespace Buthe.StageTwo.PlattGrid

open Complex Complex.Stirling

/-- The real and imaginary parts of the same Stirling polynomial enclose
the normalization and the phase at a sample. The exponent is evaluated
after cancellation of the large terms πt/4 and Re log Γ. -/
noncomputable def nodeApprox (t : ℝ) (M : ℕ) (z : ℂ) : ℝ :=
  Real.exp (Real.pi*t/4 + (logGammaStirling M (1/4+I*((t:ℂ)/2))).re) *
    (Complex.exp (I*(riemannSiegelThetaApproximant M 0 t : ℂ))*z).re

theorem nodeApprox_error (t : ℝ) (M : ℕ) (z : ℂ) (ht : 0 ≤ t) (hm : 1 ≤ M)
    (small : riemannSiegelThetaStirlingErrorBound' M 0 t ≤ 1) :
    |scaledLambda t - nodeApprox t M z| ≤
      8 * ‖riemannZeta (1/2 + I*t) - z‖ +
      24 * riemannSiegelThetaStirlingErrorBound' M 0 t * ‖z‖ := by
  let w : ℂ := 1/4+I*((t:ℂ)/2)
  let E := riemannSiegelThetaStirlingErrorBound' M 0 t
  let A := Real.exp (Real.pi*t/4 + (logGamma w).re)
  let a := Real.exp (Real.pi*t/4 + (logGammaStirling M w).re)
  let u := (Complex.exp (I*(riemannSiegelThetaApproximant M 0 t : ℂ))*z).re
  have hw : 0 < w.re := by simp [w]
  have hp : 0 ≤ A := (Real.exp_pos _).le
  have hA : A ≤ 8 := by
    change Real.exp (Real.pi*t/4 + (logGamma w).re) ≤ 8
    rw [Real.exp_add, ← Complex.norm_exp, cexp_logGamma hw]
    dsimp only [w]
    rw [show Real.pi*t/4 = Real.pi*(t/2)/2 by ring,
      show I*((t:ℂ)/2) = ((t/2:ℝ):ℂ)*I by push_cast; ring]
    exact gamma_quarter_scaled (t/2)
  have hsq : ‖w‖^2 = (1/4:ℝ)^2+(t/2)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
  have he : ‖logGammaRemainderIoi M w‖ ≤ E := by
    apply (norm_logGammaRemainderIoi_le' hm hw).trans_eq
    simp only [E, logGammaRemainderNormBound, riemannSiegelThetaStirlingErrorBound',
      Nat.cast_zero, add_zero]
    rw [show (-(2*M:ℤ)) = 2*(-(M:ℤ)) by ring,zpow_mul,zpow_ofNat,hsq]
  have hlog : |(logGammaStirling M w).re - (logGamma w).re| ≤ E := by
    rw [logGamma_eq_stirling_add_remainder hm hw, Complex.add_re, sub_add_cancel_left, abs_neg]
    exact (Complex.abs_re_le_norm _).trans he
  have hdiff : |A-a| ≤ 2*A*E := by
    let delta := (logGammaStirling M w).re - (logGamma w).re
    have eqn : a = A * Real.exp delta := by
      dsimp [A,a,delta]; rw [← Real.exp_add]; congr 1; ring
    rw [eqn, ← mul_one_sub, abs_mul, abs_of_nonneg hp, abs_sub_comm 1]
    calc
      _ ≤ A*(2*|delta|) := mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le (hlog.trans small)) hp
      _ ≤ 2*A*E := by nlinarith [mul_le_mul_of_nonneg_left hlog hp]
  have hunit : ‖Complex.exp (I*(riemannSiegelThetaApproximant M 0 t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hu : |u| ≤ ‖z‖ := by
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,hunit,one_mul])
  have hz := abs_hardyZ_sub_re_le' t (riemannSiegelThetaApproximant M 0 t) z
  have ht' := abs_riemannSiegelTheta_sub_stirling_shift_le' (N:=0) hm ht
  have he0 : 0 ≤ E := (norm_nonneg _).trans he
  have herr : |Zeta.hardyZ t - u| ≤ E*‖z‖ + ‖riemannZeta (1/2+I*t)-z‖ :=
    hz.trans (add_le_add (mul_le_mul_of_nonneg_right ht' (norm_nonneg z)) le_rfl)
  rw [scaledLambda_eq t ht, ← Real.exp_add]
  change |A*Zeta.hardyZ t-a*u| ≤ _
  rw [show A*Zeta.hardyZ t-a*u = A*(Zeta.hardyZ t-u) + (A-a)*u by ring]
  calc
    _ ≤ |A*(Zeta.hardyZ t-u)| + |(A-a)*u| := abs_add_le .. 
    _ ≤ 8*(E*‖z‖ + ‖riemannZeta (1/2+I*t)-z‖) + (2*8*E)*‖z‖ := by
      rw [abs_mul,abs_of_nonneg hp,abs_mul]
      exact add_le_add (mul_le_mul hA herr (abs_nonneg _) (by norm_num))
        (mul_le_mul (hdiff.trans (by nlinarith [mul_le_mul_of_nonneg_right hA he0])) hu
          (abs_nonneg _) (by positivity))
    _ = _ := by dsimp only [E]; ring

#print axioms nodeApprox_error
end Buthe.StageTwo.PlattGrid
