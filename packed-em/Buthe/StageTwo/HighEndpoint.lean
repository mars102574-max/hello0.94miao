import Zeta.Certificate.HardyZDefs
import Zeta.EulerMaclaurin.ErrorBound
import Zeta.Zeros.HardyZ
import Native.Encl

namespace Buthe.StageTwo.HighEndpoint

open Complex

/-- A single rational majorant suffices for all factors of the rising factorial. -/
private theorem pochhammer_bound (s : ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ m : ℕ, (∀ i < m, ‖s + (i : ℂ)‖ ≤ B) → ‖(ascPochhammer ℂ m).eval s‖ ≤ B^m
  | 0, _ => by simp
  | m + 1, h => by
    rw [ascPochhammer_succ_eval, norm_mul, pow_succ]
    exact mul_le_mul (pochhammer_bound s B hB m (fun i hi => h i (by omega)))
      (h m (by omega)) (norm_nonneg _) (pow_nonneg hB _)

private theorem coeff_bound (k : ℕ) (hk : 1 ≤ k) :
    ‖(((bernoulli k : ℝ) / ((k.factorial : ℕ) : ℝ)) : ℂ)‖ ≤ 4 / (6:ℝ)^k := by
  have h := Complex.Stirling.abs_bernoulliFun_le hk (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  rw [bernoulliFun_eval_zero] at h
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < k.factorial)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc |(bernoulli k : ℝ)| ≤ 4 * (k.factorial : ℝ) / (2 * Real.pi)^k := h
    _ ≤ 4 * (k.factorial : ℝ) / (6:ℝ)^k := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = _ := by ring

/-- Absolute Euler–Maclaurin remainder with no evaluation of a tiny oscillatory complex power.
    Discarding the extra factor 1/√N gives a coarser but entirely rational bound. -/
theorem remainder_bound (t : ℝ) (M N B : ℕ) (ht : 0 ≤ t) (hn : 1 ≤ N)
    (budget : t + (2*M+1 : ℕ) + 1 ≤ B) :
    zetaRemainderBound (1/2 + I * t) M N ≤
      (B:ℝ) / (1/2 + (2*M+1 : ℕ)) * (4 / (6:ℝ)^(2*M+2) *
        (B:ℝ)^(2*M+1) * ((N:ℝ)^(2*M+1))⁻¹) := by
  let s : ℂ := 1/2 + I * t
  let m := 2*M+1
  have re : s.re = 1/2 := by simp [s]
  have hnorm (i : ℕ) (hi : i ≤ m) : ‖s + (i:ℂ)‖ ≤ B := by
    have h : ‖s + (i:ℂ)‖ ≤ ‖(1/2:ℂ)‖ + ‖I * (t:ℂ)‖ + ‖(i:ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    simp [Real.norm_eq_abs, abs_of_nonneg ht] at h
    have cast : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
    change t + (m:ℝ) + 1 ≤ (B:ℝ) at budget
    linarith
  have powB := pochhammer_bound s B (by positivity) m (fun i hi => hnorm i hi.le)
  have pw : ‖(N:ℂ)^(-s - (m:ℂ))‖ ≤ ((N:ℝ)^m)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity : (0:ℝ) ≤ N)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    simp [re, Complex.sub_re, Complex.neg_re]
  change ‖s + (m:ℂ)‖ / (s.re + (m:ℝ)) *
    ‖(_ * (ascPochhammer ℂ m).eval s) * ((N:ℂ)^(-s-(m:ℂ)))‖ ≤ _
  rw [norm_mul, norm_mul, re]
  gcongr
  · exact hnorm m le_rfl
  · exact coeff_bound _ (by omega)

/-- Near a zero the phase error is scaled by the small computed modulus of zeta.
    Height-dependent order-two Stirling bounds can therefore use an unshifted phase. -/
theorem hardy_error (t : ℝ) (M N B : ℕ) (ht : 0 < t) (hn : 1 ≤ N)
    (budget : t + (2*M+1 : ℕ) + 1 ≤ B) :
    let z := zetaApproximant (1/2+I*t) M N
    let p := riemannSiegelThetaApproximant 2 0 t
    |Zeta.hardyZ t - (Real.cos p * z.re - Real.sin p * z.im)| ≤
      12/t^4 * ‖z‖ + (B:ℝ) / (1/2 + (2*M+1 : ℕ)) *
        (4 / (6:ℝ)^(2*M+2) * (B:ℝ)^(2*M+1) * ((N:ℝ)^(2*M+1))⁻¹) := by
  dsimp only
  rw [← BSN.re_exp_mul]
  apply (abs_hardyZ_sub_re_le' t _ _).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (abs_riemannSiegelTheta_sub_approximant_two_le ht) (norm_nonneg _)
  · let s : ℂ := 1/2 + I*t
    have hr : -(2*M+1:ℝ) < s.re := by
      rw [show s.re = 1/2 by simp [s]]
      linarith [show (0:ℝ) ≤ M by positivity]
    have h1 : s ≠ 1 := fun eq => by simpa [s] using congrArg Complex.re eq
    change ‖riemannZeta s - zetaApproximant s M N‖ ≤ _
    rw [riemannZeta_eq_approximant_add_remainder s M N hn hr h1, add_sub_cancel_left]
    exact (norm_zetaRemainder_le s M N hn hr).trans (remainder_bound t M N B ht.le hn budget)

open Enclosure

private theorem abs_upper {v : ℝ} {sign : Bool} {a b r d : ℕ}
    (h : Enclosure.Real.IsNear v sign a b r d) : |v| ≤ (a:ℝ)/b + (r:ℝ)/d := by
  have hh := abs_add_le (v - sfrac sign a b) (sfrac sign a b)
  rw [sub_add_cancel] at hh
  calc |v| ≤ |v - sfrac sign a b| + |sfrac sign a b| := hh
    _ ≤ (r:ℝ)/d + |sfrac sign a b| := add_le_add h le_rfl
    _ = _ := by cases sign <;> simp [sfrac, abs_of_nonneg (by positivity : (0:ℝ) ≤ (a:ℝ)/b), add_comm]

noncomputable def magnitude (v : Native.Encl) : ℝ := (v.cn:ℝ)/v.cd + (v.rn:ℝ)/v.rd

/-- One strict rational inequality after the three independent enclosures. -/
theorem sign_of_enclosures (t : ℝ) (M N B : ℕ) (ht : 0 < t) (hn : 1 ≤ N)
    (budget : t + (2*M+1 : ℕ) + 1 ≤ B) (x y v : Native.Encl)
    (hx : x.Encloses (zetaApproximant (1/2+I*t) M N).re)
    (hy : y.Encloses (zetaApproximant (1/2+I*t) M N).im)
    (hv : v.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 t) * (zetaApproximant (1/2+I*t) M N).re -
        Real.sin (riemannSiegelThetaApproximant 2 0 t) * (zetaApproximant (1/2+I*t) M N).im))
    (margin : 12/t^4 * (magnitude x + magnitude y) + (B:ℝ) / (1/2 + (2*M+1 : ℕ)) *
        (4 / (6:ℝ)^(2*M+2) * (B:ℝ)^(2*M+1) * ((N:ℝ)^(2*M+1))⁻¹) + (v.rn:ℝ)/v.rd < (v.cn:ℝ)/v.cd) :
    if v.neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  have upper := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (abs_upper hx) (abs_upper hy))
  have he := (hardy_error t M N B ht hn budget).trans
    (add_le_add (mul_le_mul_of_nonneg_left upper (by positivity)) le_rfl)
  change 12/t^4 * (magnitude x + magnitude y) + _ + _ < _ at margin
  change abs (_ - sfrac v.neg v.cn v.cd) ≤ (v.rn:ℝ)/v.rd at hv
  change abs (_ - _) ≤ 12/t^4 * (magnitude x + magnitude y) + _ at he
  split
  · rename_i hn
    rw [hn] at hv
    simp only [sfrac, ite_true, neg_one_mul] at hv
    linarith only [margin, (abs_le.mp he).2, (abs_le.mp hv).2]
  · rename_i hn
    have hfalse : v.neg = false := Bool.eq_false_iff.mpr hn
    rw [hfalse] at hv
    simp only [sfrac, Bool.false_eq_true, ite_false, one_mul] at hv
    linarith only [margin, (abs_le.mp he).1, (abs_le.mp hv).1]

/-- Use the same error budget in the proposal and in the mathematical certificate. -/
def marginOK (tn td M N B : ℕ) (x y v : Native.Encl) : Bool :=
  let t : ℚ := (tn : ℚ) / td
  let size (e : Native.Encl) : ℚ := (e.cn : ℚ)/e.cd + (e.rn : ℚ)/e.rd
  decide (12/t^4 * (size x + size y) + (B:ℚ)/(1/2+(2*M+1 : ℕ)) *
    (4/(6:ℚ)^(2*M+2) * (B:ℚ)^(2*M+1) * ((N:ℚ)^(2*M+1))⁻¹) + (v.rn:ℚ)/v.rd < (v.cn:ℚ)/v.cd)

theorem sign_of_grid (tn td M N B : ℕ) (x y v : Native.Encl) (hn : 0 < tn)
    (hd : 0 < td) (hN : 1 ≤ N) (budget : tn + (2*M+2)*td ≤ B*td)
    (hx : x.Encloses (zetaApproximant (1/2+I*(Enclosure.sfrac false tn td:ℝ)) M N).re)
    (hy : y.Encloses (zetaApproximant (1/2+I*(Enclosure.sfrac false tn td:ℝ)) M N).im)
    (hv : let t := Enclosure.sfrac false tn td
          let z := zetaApproximant (1/2+I*t) M N
          v.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 t) * z.re -
            Real.sin (riemannSiegelThetaApproximant 2 0 t) * z.im))
    (margin : marginOK tn td M N B x y v = true) :
    let t := Enclosure.sfrac false tn td
    if v.neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  apply sign_of_enclosures _ M N B _ hN _ x y v hx hy hv
  · dsimp only [marginOK] at margin
    have h := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true margin)
    push_cast at h
    simpa only [magnitude, Enclosure.sfrac_false_div, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using h
  · rw [Enclosure.sfrac_false_div]
    positivity
  · rw [Enclosure.sfrac_false_div]
    have q : (0:ℝ) < td := by exact_mod_cast hd
    have h : (tn:ℝ)+(2*(M:ℝ)+2)*td ≤ B*td := by exact_mod_cast budget
    push_cast
    rw [show ((tn:ℝ)/td+(2*M+1)+1) = ((tn:ℝ)+(2*M+2)*td)/td by field_simp; ring]
    exact (div_le_iff₀ q).mpr h

end Buthe.StageTwo.HighEndpoint
