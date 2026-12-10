import Buthe.StageTwo.PlattInterpolation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import PrimeNumberTheoremAnd.ZetaBounds

namespace Buthe.StageTwo.PlattGrid

open Complex MeasureTheory

private theorem beta_quarter (y : ℝ) :
    ‖betaIntegral (1/4 + y*I) (1/4)‖ ≤ ‖betaIntegral (1/4) (1/4)‖ := by
  let f := fun x : ℝ => x ^ (-(3/4) : ℝ) * (1-x) ^ (-(3/4) : ℝ)
  have realBeta : betaIntegral (1/4) (1/4) = ((∫ x in (0:ℝ)..1, f x : ℝ) : ℂ) := by
    rw [betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    dsimp only [f]
    rw [ofReal_mul, ofReal_cpow hx.1, ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    norm_num
  calc
    _ ≤ ∫ x : ℝ in 0..1, ‖(x:ℂ) ^ ((1/4 + y*I) - 1) * (1-(x:ℂ)) ^ ((1/4:ℂ)-1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ x : ℝ in 0..1, f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      dsimp only [f]
      rw [norm_mul, show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_nonneg hx.1 (by norm_num),
        norm_cpow_eq_rpow_re_of_nonneg (sub_nonneg.mpr hx.2) (by norm_num)]
      norm_num
    _ ≤ _ := by rw [realBeta, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _

private theorem gamma_quarter_le_four : Real.Gamma (1/4) ≤ 4 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ (3/4:ℝ) by norm_num)
    (show 0 ≤ (1/4:ℝ) by norm_num) (by norm_num)
  norm_num [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  have recur := Real.Gamma_add_one (by norm_num : (1/4:ℝ) ≠ 0)
  norm_num at recur
  linarith

/-- Reflection at 1/2 bounds the normalized half-line Gamma factor uniformly. -/
private theorem gamma_half_scaled (y : ℝ) :
    Real.exp (Real.pi*y/2) * ‖Gamma (1/2 + y*I)‖ ≤ 2 * Real.sqrt Real.pi := by
  let z : ℂ := 1/2 + y*I
  have conjz : 1-z = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z]
    ring
  have trig : Complex.sin ((Real.pi : ℂ)*z) = ((Real.cosh (Real.pi*y) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ)*z = (Real.pi:ℂ)/2 + ((Real.pi*y:ℝ):ℂ)*I by
      dsimp [z]; push_cast; ring, Complex.sin_add]
    simp [Complex.cos_mul_I, Complex.ofReal_cosh]
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [conjz, Complex.Gamma_conj, norm_mul, norm_conj, trig, norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.cosh_pos _).le] at h
  have ex : Real.exp (Real.pi*y) ≤ 2 * Real.cosh (Real.pi*y) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi*y))]
  have hmul := mul_le_mul_of_nonneg_right ex
    (mul_nonneg (norm_nonneg (Gamma z)) (norm_nonneg (Gamma z)))
  have heq := (eq_div_iff (Real.cosh_pos _).ne').mp h
  have square : Real.exp (Real.pi*y/2) ^ 2 = Real.exp (Real.pi*y) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  change Real.exp (Real.pi*y/2) * ‖Gamma z‖ ≤ _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, square, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  nlinarith only [hmul, heq, Real.pi_pos]

/-- The beta integral compares the Gamma factors at 1/4 and 1/2 without a
height-dependent Stirling constant. -/
theorem gamma_quarter_scaled (y : ℝ) :
    Real.exp (Real.pi*y/2) * ‖Gamma (1/4 + y*I)‖ ≤ 8 := by
  have B := congrArg norm (Gamma_mul_Gamma_eq_betaIntegral
    (s := 1/4 + y*I) (t := 1/4) (by norm_num) (by norm_num))
  have R := congrArg norm (Gamma_mul_Gamma_eq_betaIntegral
    (s := 1/4) (t := 1/4) (by norm_num) (by norm_num))
  rw [norm_mul, norm_mul, show (1/4 + y*I + 1/4 : ℂ) = 1/2 + y*I by ring] at B
  rw [norm_mul, norm_mul, show (1/4 + 1/4 : ℂ) = 1/2 by norm_num] at R
  have q : ‖Gamma (1/4 : ℂ)‖ = Real.Gamma (1/4) := by
    rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num, Complex.Gamma_ofReal,
      Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le]
  have half : ‖Gamma (1/2:ℂ)‖ = Real.sqrt Real.pi := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [q] at B
  rw [q, half] at R
  have h := mul_le_mul_of_nonneg_left (beta_quarter y) (norm_nonneg (Gamma (1/2 + y*I)))
  rw [← B] at h
  have p := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/4)
  have step := mul_le_mul_of_nonneg_left h (Real.exp_pos (Real.pi*y/2)).le
  have hs := mul_le_mul_of_nonneg_right (gamma_half_scaled y) (norm_nonneg (betaIntegral (1/4) (1/4)))
  have product : (Real.exp (Real.pi*y/2) * ‖Gamma (1/4+y*I)‖) * Real.Gamma (1/4) ≤
      (2 * Real.Gamma (1/4)) * Real.Gamma (1/4) := by
    calc
      _ ≤ (Real.exp (Real.pi*y/2) * ‖Gamma (1/2+y*I)‖) * ‖betaIntegral (1/4) (1/4)‖ := by
        simpa only [mul_assoc] using step
      _ ≤ _ := hs.trans_eq (by rw [mul_assoc, ← R, ← mul_assoc])
  exact ((le_of_mul_le_mul_right product p)).trans (by linarith [gamma_quarter_le_four])

/-- A one-term Euler–Maclaurin bound on the whole critical line, including
the bounded range of heights where an asymptotic estimate would not apply. -/
theorem critical_zeta_affine (t : ℝ) : ‖riemannZeta (1/2 + t*I)‖ ≤ 5 + 2*|t| := by
  let s : ℂ := 1/2 + t*I
  have re : s.re = 1/2 := by norm_num [s]
  have hs0 : s ≠ 0 := by intro h; rw [h] at re; norm_num at re
  have hs1 : s ≠ 1 := by intro h; rw [h] at re; norm_num at re
  let E := ∫ x in Set.Ioi (1:ℝ), (↑⌊x⌋ + 1/2 - x) / (x:ℂ)^(s+1)
  have tail : ‖E‖ ≤ 2 := by
    simpa [E, s] using ZetaBnd_aux1b 1 (by decide) (σ := (1/2 : ℝ)) (t := t) (by norm_num)
  have eqn : riemannZeta s = 1 + (-1)/(1-s) + (-1)/2 + s*E := by
    rw [← Zeta0EqZeta (N := 1) (by decide) (by rw [re]; norm_num) hs1]
    norm_num [riemannZeta0, Finset.sum_range_succ, Complex.zero_cpow hs0, E]
  have ns : ‖s‖ ≤ 1/2 + |t| := by
    simpa [s, norm_div, norm_mul, Real.norm_eq_abs] using
      norm_add_le (1/2:ℂ) ((t:ℂ)*I)
  have pole : 1/2 ≤ ‖1-s‖ := by
    have h := Complex.re_le_norm (1-s)
    rw [Complex.sub_re, Complex.one_re, re] at h
    linarith
  have invBound : ‖(-1:ℂ)/(1-s)‖ ≤ 2 := by
    rw [norm_div, norm_neg, norm_one, div_le_iff₀ (by linarith : 0 < ‖1-s‖)]
    linarith
  have tailBound := mul_le_mul ns tail (norm_nonneg E) (by positivity : 0 ≤ 1/2 + |t|)
  change ‖riemannZeta s‖ ≤ _
  rw [eqn]
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖(-1:ℂ)/(1-s)‖ + ‖(-1:ℂ)/2‖ + ‖s*E‖ := by
      exact (norm_add_le ..).trans (add_le_add_left
        ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
    _ ≤ _ := by
      simp only [norm_one, norm_div (-1:ℂ) 2, norm_neg, RCLike.norm_ofNat, norm_mul]
      linarith [abs_nonneg t]

theorem critical_zeta_bound (t : ℝ) : ‖riemannZeta (1/2 + t*I)‖ ≤ 5 * (1 + |t|) := by
  linarith [critical_zeta_affine t, abs_nonneg t]

theorem scaledLambda_affine (t : ℝ) : |scaledLambda t| ≤ 40 + 16*|t| := by
  let g := Gamma (1/4 + I*((t:ℂ)/2))
  let z := riemannZeta (1/2 + I*(t:ℂ))
  have unitPhase : ‖(Real.pi:ℂ) ^ (-(I*(t:ℂ)/2))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp
  have gamma : Real.exp (Real.pi*t/4) * ‖g‖ ≤ 8 := by
    dsimp only [g]
    rw [show Real.pi*t/4 = Real.pi*(t/2)/2 by ring,
      show I*((t:ℂ)/2) = ((t/2:ℝ):ℂ)*I by push_cast; ring]
    exact gamma_quarter_scaled (t/2)
  have zeta : ‖z‖ ≤ 5 + 2*|t| := by simpa [z, mul_comm I] using critical_zeta_affine t
  have major := mul_le_mul gamma zeta (norm_nonneg z) (by norm_num)
  rw [scaledLambda, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le).trans
  rw [norm_mul, norm_mul, unitPhase, one_mul]
  change Real.exp _ * (‖g‖ * ‖z‖) ≤ _
  linarith only [major]

theorem scaledLambda_growth (t : ℝ) : |scaledLambda t| ≤ 40 * (1 + |t|) := by
  linarith [scaledLambda_affine t, abs_nonneg t]

/-- One omitted side of the A=16 grid. The starting sample may lie on
either side of the target. The affine growth estimate covers both initial v4 windows
with room for the full omitted stencil. -/
theorem first_two_windows_tail (a c d start step : ℝ) (hc : 59/50 ≤ c)
    (hd : 9 ≤ d) (hs : |start| ≤ 3000000) (hh : |step| ≤ 1/16) :
    let term := fun n : ℕ => scaledLambda (start+n*step) * weight a c (d+n*(1/16))
    Summable (fun n => |term n|) ∧ (∑' n, |term n|) ≤ 1/2^111 := by
  dsimp only
  have growth (n : ℕ) : |scaledLambda (start+n*step)| ≤ 48000080 * (2:ℝ)^n := by
    have powers : (n:ℝ) + 1 ≤ (2:ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have loc : |start+n*step| ≤ 3000000+(n:ℝ)*(1/16) := by
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
      exact add_le_add hs (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n))
    linarith only [scaledLambda_affine (start+n*step), loc, powers, Nat.cast_nonneg (α := ℝ) n]
  have drift : 13/10 ≤ 2*c*d*(1/16) := calc
    (13/10:ℝ) ≤ 2*(59/50)*9*(1/16) := by norm_num
    _ ≤ _ := by gcongr
  have decay : 191/2 ≤ c*d^2 := calc
    (191/2:ℝ) ≤ (59/50)*9^2 := by norm_num
    _ ≤ _ := by gcongr
  have ratio : 2 * Real.exp (-2*c*d*(1/16)) ≤ 4/7 := by
    rw [show -2*c*d*(1/16) = -(2*c*d*(1/16)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have e : (7/2:ℝ) ≤ Real.exp (13/10) := by
      rw [show (13/10:ℝ) = 1+3/10 by norm_num, Real.exp_add]
      calc
        _ ≤ (27/10:ℝ)*(13/10) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith [Real.exp_one_gt_d9])
          (by linarith [Real.add_one_le_exp (3/10)]) (by norm_num) (Real.exp_pos _).le
    linarith only [Real.exp_le_exp.mpr drift, e]
  have small : Real.exp (-c*d^2) ≤ 1/(16487/10000:ℝ)^191 := by
    rw [show -c*d^2 = -(c*d^2) by ring, Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    calc
      (16487/10000:ℝ)^191 ≤ (Real.exp (1/2))^191 := by
        gcongr
        have e : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        apply (sq_le_sq₀ (by norm_num) (Real.exp_pos _).le).mp
        rw [e]
        linarith only [Real.exp_one_gt_d9]
      _ = Real.exp (191/2) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr decay
  have bound := omittedTail a c d (1/16) 48000080 2 (by linarith) (by norm_num)
    (by norm_num) (by linarith : 2 * Real.exp (-2*c*d*(1/16)) < 1) _ growth
  refine ⟨bound.1, bound.2.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  calc
    _ ≤ 48000080 * (1/(16487/10000:ℝ)^191) * 2^111 := by gcongr
    _ ≤ 3/7 := by norm_num
    _ ≤ _ := by linarith only [ratio]

#print axioms scaledLambda_growth
theorem first_window_tail (a c d start step : ℝ) (hc : 59/50 ≤ c)
    (hd : 9 ≤ d) (hs : |start| ≤ 1200000) (hh : |step| ≤ 1/16) :
    let term := fun n : ℕ => scaledLambda (start+n*step) * weight a c (d+n*(1/16))
    Summable (fun n => |term n|) ∧ (∑' n, |term n|) ≤ 1/2^111 :=
  first_two_windows_tail a c d start step hc hd (hs.trans (by norm_num)) hh

#print axioms first_two_windows_tail

/-- Exact binary64 value of the interpolation width passed to arb_set_d by
the measured producer. This avoids treating the decimal 0.65 as exact. -/
theorem measured_width : (59/50 : ℝ) ≤
    1 / (2 * (5854679515581645 / 9007199254740992 : ℝ)^2) := by norm_num

noncomputable def gridTerm (t : ℝ) (j : ℤ) : ℝ :=
  scaledLambda (j/16) * weight (Real.pi*16)
    (1 / (2 * (5854679515581645 / 9007199254740992 : ℝ)^2)) (j/16-t)

/-- Keeping indices k-143 through k+144 leaves two absolutely convergent
tails with combined mass at most 2⁻¹¹⁰, uniformly throughout the first two windows. -/
theorem stencil_tails (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2192283) :
    let k := ⌊16*t⌋
    let l := fun n : ℕ => |gridTerm t (k-144-n)|
    let r := fun n : ℕ => |gridTerm t (k+145+n)|
    Summable l ∧ Summable r ∧ (∑' n, l n) + (∑' n, r n) ≤ 1/2^110 := by
  let k := ⌊16*t⌋
  have low : (k:ℝ) ≤ 16*t := Int.floor_le _
  have high : 16*t < (k:ℝ)+1 := Int.lt_floor_add_one _
  let L : ℝ := (k-144 : ℤ)/16
  let R : ℝ := (k+145 : ℤ)/16
  have hL : L = ((k:ℝ)-144)/16 := by simp [L]
  have hR : R = ((k:ℝ)+145)/16 := by simp [R]
  let c : ℝ := 1/(2*(5854679515581645 / 9007199254740992 : ℝ)^2)
  have lhs := first_two_windows_tail (Real.pi*16) c (t-L) L (-(1/16)) measured_width
    (by linarith) ((abs_le).mpr ⟨by linarith, by linarith⟩) (by norm_num)
  have rhs := first_two_windows_tail (Real.pi*16) c (R-t) R (1/16) measured_width
    (by linarith) ((abs_le).mpr ⟨by linarith, by linarith⟩) (by norm_num)
  have even (u : ℝ) : weight (Real.pi*16) c (-u) = weight (Real.pi*16) c u := by
    simp [weight]
  have leftTerm (n : ℕ) :
      gridTerm t (k-144-n) = scaledLambda (L+n*(-(1/16))) *
        weight (Real.pi*16) c ((t-L)+n*(1/16)) := by
    have posn : ((k-144-(n:ℤ):ℤ):ℝ)/16 = L+n*(-(1/16)) := by
      rw [hL]; push_cast; ring
    rw [gridTerm, posn, show L+n*(-(1/16))-t = -((t-L)+n*(1/16)) by ring]
    exact congrArg (scaledLambda _ * ·) (even _)
  have rightTerm (n : ℕ) :
      gridTerm t (k+145+n) = scaledLambda (R+n*(1/16)) *
        weight (Real.pi*16) c ((R-t)+n*(1/16)) := by
    have posn : ((k+145+(n:ℤ):ℤ):ℝ)/16 = R+n*(1/16) := by
      rw [hR]; push_cast; ring
    rw [gridTerm, posn, show R+n*(1/16)-t = (R-t)+n*(1/16) by ring]
  change Summable (fun n : ℕ => |gridTerm t (k-144-n)|) ∧
    Summable (fun n : ℕ => |gridTerm t (k+145+n)|) ∧
    (∑' n : ℕ, |gridTerm t (k-144-n)|) + (∑' n : ℕ, |gridTerm t (k+145+n)|) ≤ _
  simp only [leftTerm, rightTerm]
  exact ⟨lhs.1, rhs.1, (add_le_add lhs.2 rhs.2).trans (by norm_num)⟩

#print axioms stencil_tails

/-- Error of replacing the infinite Gaussian–sinc sampling series by the
actual 288-term stencil. Aliasing of the infinite series is a separate term. -/
theorem stencil_truncation (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2192283) :
    |(∑' j : ℤ, gridTerm t j) -
        ∑ n ∈ Finset.range 288, gridTerm t (⌊16*t⌋-143+n)| ≤ 1/2^110 := by
  let k := ⌊16*t⌋
  let f : ℤ → ℝ := fun j => gridTerm t (k-143+j)
  have negIdx (n : ℕ) : f (-(n+1)) = gridTerm t (k-144-n) := by
    dsimp [f]; congr 1; omega
  have posIdx (n : ℕ) : f ((n+288:ℕ):ℤ) = gridTerm t (k+145+n) := by
    dsimp [f]; congr 1; omega
  obtain ⟨leftSum, rightSum, mass⟩ := stencil_tails t lo hi
  have leftNorm : Summable (fun n : ℕ => ‖f (-(n+1))‖) := by
    simpa only [Real.norm_eq_abs, negIdx] using leftSum
  have rightNorm : Summable (fun n : ℕ => ‖f ((n+288:ℕ):ℤ)‖) := by
    simpa only [Real.norm_eq_abs, posIdx] using rightSum
  have posSum : Summable (fun n : ℕ => f n) := (summable_nat_add_iff 288).mp rightNorm.of_norm
  have shift : (∑' j : ℤ, f j) = ∑' j : ℤ, gridTerm t j :=
    (Equiv.addLeft (k-143)).tsum_eq _
  rw [← shift, tsum_of_nat_of_neg_add_one posSum leftNorm.of_norm, ← posSum.sum_add_tsum_nat_add 288]
  change |((∑ n ∈ Finset.range 288, f n) + _) + _ - (∑ n ∈ Finset.range 288, f n)| ≤ _
  rw [add_assoc, add_sub_cancel_left]
  apply (abs_add_le ..).trans
  have estimate := add_le_add (norm_tsum_le_tsum_norm rightNorm) (norm_tsum_le_tsum_norm leftNorm)
  simp only [Real.norm_eq_abs, posIdx, negIdx] at estimate ⊢
  exact estimate.trans (by simpa only [add_comm] using mass)

#print axioms stencil_truncation

/-- Error budget for the finite dot product at an actual endpoint. The
spectral alias bound and the node/weight enclosures are explicit inputs. -/
theorem endpoint_error (t aliasError : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2192283)
    (mid coeff rad err : ℕ → ℝ)
    (spectral : |scaledLambda t - ∑' j : ℤ, gridTerm t j| ≤ aliasError) :
    let value := fun n : ℕ => ((⌊16*t⌋-143+n : ℤ) : ℝ)/16
    let kernel := fun n : ℕ => weight (Real.pi*16)
      (1 / (2 * (5854679515581645 / 9007199254740992 : ℝ)^2)) (value n - t)
    (∀ n ∈ Finset.range 288, |scaledLambda (value n) - mid n| ≤ rad n) →
    (∀ n ∈ Finset.range 288, |kernel n - coeff n| ≤ err n) →
    |scaledLambda t - ∑ n ∈ Finset.range 288, mid n * coeff n| ≤
      aliasError + 1/2^110 + ∑ n ∈ Finset.range 288, (rad n * |kernel n| + |mid n| * err n) := by
  intro value kernel hs hk
  have trunc := stencil_truncation t lo hi
  have dot := dot_error (Finset.range 288) (fun n => scaledLambda (value n)) mid kernel coeff rad err hs hk
  have first := (abs_sub_le (scaledLambda t) (∑' j : ℤ, gridTerm t j)
    (∑ n ∈ Finset.range 288, gridTerm t (⌊16*t⌋-143+n))).trans (add_le_add spectral trunc)
  exact (abs_sub_le _ _ _).trans (add_le_add first dot)

#print axioms endpoint_error

end Buthe.StageTwo.PlattGrid
