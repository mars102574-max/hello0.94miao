module

public import Buthe.Spec
public import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 在 Lean 中证明临界线上存在一个 ζ 零点

`exists_critical_zero` 是无条件定理。两个输入高度是围绕 π/log 2 选取的
有理采样点，用来简化积分右端的相位。它们不取自零点表。

推导顺序：
* 将完备 ζ 写成两个 θ 积分之和并扣除极点项。
* 截断 θ 的高斯级数和积分区间，将首项中的指数用 200 项多项式逼近。
* 对单项式精确积分，作有理运算，并在误差预算内判定两个 Hardy Z 值的符号。
* 由介值定理得到临界线上真实 ζ 零点的存在性。

换搜索高度时需要重新选择采样点，重证相位误差和端点符号。
若要细化到更窄的区间，需要相应收紧截断与求值误差，直至能区分两端的符号。
构造 `ValidZeroList` 另外需要唯一性、重数和全频带的覆盖证明。
-/

@[expose] public section

namespace Buthe.HardyZero

open Complex HurwitzZeta Set MeasureTheory
open scoped Real
noncomputable section

/-- The positive-frequency Jacobi theta series at the imaginary argument i u. -/
def theta (u : ℝ) : ℝ := (cosKernel 0 u - 1) / 2

def term (u : ℝ) (n : ℕ) : ℝ := Real.exp (-Real.pi * ((n : ℝ) + 1)^2 * u)

theorem hasSum_theta {u : ℝ} (hu : 0 < u) : HasSum (term u) (theta u) := by
  apply ((hasSum_nat_cosKernel₀ 0 hu).div_const 2).congr_fun
  intro n
  simp [term]

/-- Dropping terms n ≥ N costs at most twice the first omitted term, uniformly for u ≥ 1. -/
theorem theta_truncation (N : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ theta u - ∑ n ∈ Finset.range N, term u n ∧
    theta u - ∑ n ∈ Finset.range N, term u n ≤ 2 * term u N := by
  have hs := hasSum_theta (lt_of_lt_of_le zero_lt_one hu)
  have ht := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at ht
  rw [show theta u - ∑ n ∈ Finset.range N, term u n = ∑' k : ℕ, term u (k + N) by linarith]
  refine ⟨tsum_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  have hratio : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left (term u N)
  calc
    _ ≤ ∑' k : ℕ, term u N * (1/2 : ℝ)^k := by
      apply ((summable_nat_add_iff N).mpr hs.summable).tsum_le_tsum _ hg.summable
      intro k
      have hk : 0 ≤ (k : ℝ) := by positivity
      have hπ : 1 ≤ Real.pi * u := by nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hu) Real.pi_pos.le]
      have hd : (k : ℝ) ≤ ((k : ℝ) + N + 1)^2 - ((N : ℝ) + 1)^2 := by
        nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
      calc
        term u (k + N) ≤ term u N * Real.exp (-1)^k := by
          rw [term, term, ← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (show 0 ≤ ((k : ℝ) + N + 1)^2 - (N + 1 : ℝ)^2 by linarith)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hratio _) (Real.exp_pos _).le
    _ = _ := by rw [hg.tsum_eq]; ring

private abbrev pair := hurwitzEvenFEPair 0

private def upper := (Ioi (1 : ℝ)).indicator pair.f_modif
private def lower := (Ioo (0 : ℝ) 1).indicator pair.f_modif

private theorem convergent_part (s : ℂ) {S : Set ℝ} (hm : MeasurableSet S) :
    MellinConvergent (S.indicator pair.f_modif) s := by
  have hf : MellinConvergent pair.f_modif s := (pair.isStrongFEPair_toStrongFEPair.hasMellin s).1
  change IntegrableOn _ _ _
  apply (hf.indicator hm).congr_fun _ measurableSet_Ioi
  intro u _
  exact Set.indicator_smul_apply S (fun u : ℝ => (u : ℂ) ^ (s - 1)) pair.f_modif u

private theorem reflection {u : ℝ} (hu : 0 < u) :
    lower u = (u : ℂ) ^ (-(1/2 : ℂ)) • upper (u ^ (-1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  by_cases h : u < 1
  · have h1 : 1 < u⁻¹ := (one_lt_inv₀ hu).mpr h
    rw [lower, upper, indicator_of_mem (show u ∈ Ioo 0 1 from ⟨hu,h⟩), indicator_of_mem h1]
    have hfe := pair.toStrongFEPair.h_feq (u⁻¹) (inv_pos.mpr hu)
    change pair.f_modif (1 / u⁻¹) = ((1 : ℂ) * ↑(u⁻¹ ^ (1/2 : ℝ))) • pair.symm.f_modif (u⁻¹) at hfe
    rw [one_div, inv_inv, one_mul, hurwitzEvenFEPair_zero_symm, Real.inv_rpow hu.le] at hfe
    convert hfe using 2
    rw [← Real.rpow_neg hu.le, Complex.ofReal_cpow hu.le]
    push_cast
    rfl
  · have h1 : ¬ 1 < u⁻¹ := fun hh => h ((one_lt_inv₀ hu).mp hh)
    simp [lower, upper, Set.indicator, Set.mem_Ioo, Set.mem_Ioi, h, h1]

private theorem lower_mellin (s : ℂ) : mellin lower s = mellin upper (1 / 2 - s) := by
  calc
    _ = mellin (fun u : ℝ => (u : ℂ) ^ (-(1/2 : ℂ)) • upper (u ^ (-1 : ℝ))) s :=
      setIntegral_congr_fun measurableSet_Ioi (fun u hu => congrArg _ (reflection hu))
    _ = _ := by rw [mellin_cpow_smul, mellin_comp_rpow]; norm_num; ring_nf

private theorem split_mellin (s : ℂ) :
    mellin pair.f_modif s = mellin upper s + mellin upper (1 / 2 - s) := by
  rw [← lower_mellin]
  refine Eq.trans ?_ (hasMellin_add (convergent_part s measurableSet_Ioi)
    (convergent_part s measurableSet_Ioo)).2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  suffices h : pair.f_modif u = upper u + lower u from congrArg (fun v : ℂ => (u : ℂ)^(s-1) • v) h
  rcases lt_trichotomy u 1 with h | rfl | h
  · simp [upper, lower, Set.indicator, hu, h, not_lt_of_gt h]
  · simp [upper, lower, WeakFEPair.f_modif]
  · simp [upper, lower, Set.indicator, h, not_lt_of_gt h]

/-- Upper-half theta integral for evaluating the completed zeta without its Gamma factor. -/
def thetaMoment (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi 1, (u : ℂ) ^ (s / 2 - 1) * (theta u : ℂ)

private theorem upper_eq (s : ℂ) : mellin upper (s/2) = 2 * thetaMoment s := by
  unfold mellin upper
  have ind (u : ℝ) := Set.indicator_smul_apply (Ioi (1 : ℝ))
    (fun v : ℝ => (v : ℂ) ^ (s/2 - 1)) pair.f_modif u
  change (∫ u : ℝ in Ioi 0, (u : ℂ) ^ (s/2 - 1) • ((Ioi (1 : ℝ)).indicator pair.f_modif u)) = _
  simp_rw [← ind]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]
  rw [thetaMoment, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 1 < u := hu
  simp [WeakFEPair.f_modif, Set.indicator, hu', not_lt_of_gt hu', hurwitzEvenFEPair,
    theta, evenKernel_eq_cosKernel_of_zero, smul_eq_mul] ; ring

theorem completed_eq_thetaMoments (s : ℂ) :
    completedRiemannZeta s = thetaMoment s + thetaMoment (1 - s) - 1/s - 1/(1-s) := by
  rw [completedRiemannZeta_eq]
  change mellin pair.f_modif (s/2) / 2 - _ - _ = _
  rw [split_mellin, upper_eq, show (1/2 : ℂ) - s/2 = (1-s)/2 by ring, upper_eq]
  ring


def line (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
def weight (t u : ℝ) : ℂ := (u : ℂ) ^ (line t / 2 - 1)

theorem weight_bound (t : ℝ) {u : ℝ} (hu : 1 ≤ u) : ‖weight t u‖ ≤ 1 := by
  rw [weight, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply Real.rpow_le_one_of_one_le_of_nonpos hu
  norm_num [line]

theorem weight_cont (t : ℝ) : ContinuousOn (weight t) (Ioi 0) := by
  intro u hu
  exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hu))).continuousWithinAt

theorem theta_cont : ContinuousOn theta (Ioi 0) :=
  ((continuousOn_cosKernel 0).sub continuousOn_const).div_const 2

def weighted (t : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℂ := weight t u * ↑(f u)

theorem weighted_int (t : ℝ) {a : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) {L C : ℝ} (hL : 0 < L)
    (hf : ∀ u ∈ Ioi a, |f u| ≤ C * Real.exp (-L * u)) :
    IntegrableOn (weighted t f) (Ioi a) := by
  have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) a).const_mul C
  refine hdom.mono' ?_ ?_
  · exact (((weight_cont t).mul (Complex.continuous_ofReal.comp_continuousOn hc)).mono
      (Ioi_subset_Ioi (by linarith : (0:ℝ) ≤ a))).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound t (ha.trans (le_of_lt hu)))).trans (hf u hu)

theorem weighted_bound (t : ℝ) {a : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ} {L C : ℝ}
    (hL : 0 < L) (hf : ∀ u ∈ Ioi a, |f u| ≤ C * Real.exp (-L * u)) :
    ‖∫ u in Ioi a, weighted t f u‖ ≤ C * (Real.exp (-L * a) / L) := by
  have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) a).const_mul C
  have H := norm_integral_le_of_norm_le (f := weighted t f) hdom (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound t (ha.trans (le_of_lt hu)))).trans (hf u hu))
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hL)] at H
  simpa only [neg_div_neg_eq] using H

private def gaussian (u : ℝ) : ℝ := Real.exp (-Real.pi * u)

private theorem theta_sub_gaussian {u : ℝ} (hu : 1 ≤ u) :
    |theta u - gaussian u| ≤ 2 * Real.exp (-12 * u) := by
  obtain ⟨hp, hb⟩ := theta_truncation 1 hu
  simp [term, gaussian] at hp hb ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  apply le_trans (sub_le_iff_le_add.mpr hb)
  gcongr
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
    (show 0 ≤ u by linarith)]

private theorem gaussian_dom {u : ℝ} (hu : 0 ≤ u) : |gaussian u| ≤ 1 * Real.exp (-3 * u) := by
  rw [gaussian, abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) hu]

private theorem moment_gaussian_error (t : ℝ) :
    ‖thetaMoment (line t) - ∫ u : ℝ in 1..16, weighted t gaussian u‖ ≤
      2 * (Real.exp (-12) / 12) + Real.exp (-48) / 3 := by
  have hg : Continuous gaussian := by unfold gaussian; fun_prop
  have hgI (a : ℝ) (ha : 1 ≤ a) := weighted_int t ha hg.continuousOn (by norm_num : (0:ℝ) < 3)
    (fun u (hu : a < u) => gaussian_dom (by linarith : 0 ≤ u))
  have hdiff := weighted_int t le_rfl (theta_cont.sub hg.continuousOn) (by norm_num : (0:ℝ) < 12)
    (fun u (hu : 1 < u) => theta_sub_gaussian hu.le)
  have hsplit := integral_add hdiff (hgI 1 le_rfl)
  have hfull : thetaMoment (line t) = (∫ u in Ioi 1, weighted t (theta - gaussian) u)
      + ∫ u in Ioi 1, weighted t gaussian u := by
    rw [← hsplit]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    change weight t u * (theta u : ℂ) = _
    simp [weighted, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [hfull, ← intervalIntegral.integral_interval_add_Ioi (hgI 1 le_rfl) (hgI 16 (by norm_num)),
    show ∀ A B C : ℂ, A + (B+C) - B = A+C by intros; ring]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · simpa using weighted_bound t le_rfl (f := theta - gaussian) (L := 12) (C := 2) (by norm_num)
      (fun u (hu : 1 < u) => theta_sub_gaussian hu.le)
  · convert weighted_bound t (a := 16) (by norm_num) (L := 3) (C := 1) (by norm_num)
      (fun u (hu : 16 < u) => gaussian_dom (by linarith : 0 ≤ u)) using 1 ; norm_num

private theorem norm_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa [dist_eq_norm] using dist_triangle x y z

private def p : ℚ := 3141592653589793 / 1000000000000000

private def polynomial (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 200, ((-(p : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ))

private theorem gaussian_polynomial {u : ℝ} (hu : u ∈ Icc 1 16) :
    ‖(gaussian u : ℂ) - polynomial u‖ ≤ 1 / 10^10 := by
  obtain ⟨hu1, hu2⟩ := hu
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hlo : (p : ℝ) ≤ Real.pi := by
    norm_num [p]; linarith [Real.pi_gt_d20]
  have hhi : Real.pi - (p : ℝ) ≤ 1/10^14 := by
    norm_num [p]; linarith [Real.pi_lt_d20]
  have hδ : 0 ≤ (Real.pi - (p : ℝ))*u := mul_nonneg (sub_nonneg.mpr hlo) (by linarith)
  have hs : Real.exp (-(p : ℝ)*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : |Real.exp (-Real.pi*u) - Real.exp (-(p : ℝ)*u)| ≤ (Real.pi - (p : ℝ))*u := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
    have he := Real.add_one_le_exp (-((Real.pi - (p : ℝ))*u))
    have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (-(p : ℝ)*u)).le
    rw [← Real.exp_add, show -(p : ℝ)*u + -((Real.pi - (p : ℝ))*u) = -Real.pi*u by ring] at hm
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hδ]
  let z : ℂ := -(p : ℂ)*u
  have hn : ‖z‖ ≤ 51 := by
    rw [show z = ((-(p : ℝ)*u : ℝ) : ℂ) by simp [z], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [mul_nonneg hp.le (show 0 ≤ u by linarith)] : -(p : ℝ)*u ≤ 0)]
    norm_num [p] at *
    linarith
  have ht := Complex.exp_bound' (x := z) (n := 200) (by norm_num; linarith)
  have hpoly : ‖Complex.exp z - polynomial u‖ ≤ (51 : ℝ)^200 / (Nat.factorial 200) * 2 := by
    refine ht.trans ?_
    gcongr
  have hsmall : (51 : ℝ)^200 / (Nat.factorial 200) * 2 ≤ 1 / 10^13 := by norm_num [Nat.factorial]
  have hcast : Complex.exp z = ((Real.exp (-(p : ℝ)*u) : ℝ) : ℂ) := by simp [z, Complex.ofReal_exp]
  have herr : ‖(gaussian u : ℂ) - Complex.exp z‖ ≤ (Real.pi - (p : ℝ))*u := by
    rw [hcast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdiff
  have := norm_triangle ((gaussian u : ℝ) : ℂ) (Complex.exp z) (polynomial u)
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ u by linarith)]

private def integratedPoly (t : ℝ) : ℂ := ∫ u : ℝ in 1..16, weight t u * polynomial u

private theorem moment_error (t : ℝ) :
    ‖thetaMoment (line t) - integratedPoly t‖ ≤ 1 / 500000 := by
  have hw : ContinuousOn (weight t) (uIcc 1 16) :=
    (weight_cont t).mono (by rw [uIcc_of_le (by norm_num)]; intro u hu; exact lt_of_lt_of_le zero_lt_one hu.1)
  have hg : Continuous gaussian := by unfold gaussian; fun_prop
  have hp : Continuous polynomial := by unfold polynomial; fun_prop
  have hc : IntervalIntegrable (fun u => weight t u * (gaussian u : ℂ)) volume 1 16 := (hw.mul (Complex.continuous_ofReal.comp hg).continuousOn).intervalIntegrable (μ := volume)
  have hc' : IntervalIntegrable (fun u => weight t u * polynomial u) volume 1 16 := (hw.mul hp.continuousOn).intervalIntegrable (μ := volume)
  have h : ‖(∫ u : ℝ in 1..16, weighted t gaussian u) - integratedPoly t‖ ≤ 15 / 10^10 := by
    unfold integratedPoly weighted
    rw [← intervalIntegral.integral_sub hc hc']
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := 16)
      (f := fun u : ℝ => weight t u * ↑(gaussian u) - weight t u * polynomial u)
      (C := 1/10^10) (by
        intro u hu
        rw [Set.uIoc_of_le (by norm_num)] at hu
        rw [← mul_sub, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound t hu.1.le)).trans (gaussian_polynomial ⟨hu.1.le,hu.2⟩))
    convert hbound using 1 ; norm_num
  have hex (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (37 / 100 : ℝ)^n := by
    rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) _
  have h12 := hex 12
  have h48 := hex 48
  norm_num at h12 h48
  linarith [norm_triangle (thetaMoment (line t)) (∫ u : ℝ in 1..16, weighted t gaussian u) (integratedPoly t),
    moment_gaussian_error t]

private def primitive (L w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 200, (-L)^k / (k.factorial : ℂ) / (w + k)

private theorem integrated_exact (t : ℝ) :
    integratedPoly t = (16 : ℂ) ^ (line t/2) * primitive (16 * (p : ℂ)) (line t/2) -
      primitive (p : ℂ) (line t/2) := by
  let w := line t/2
  let f (k : ℕ) (u : ℝ) := ((-(p : ℂ))^k/k.factorial) * ((u : ℂ) ^ (w + k - 1))
  have hx (u : ℝ) (hu : u ∈ uIcc 1 16) :
      weight t u * polynomial u = ∑ k ∈ Finset.range 200, f k u := by
    rw [uIcc_of_le (by norm_num)] at hu
    have hz : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    rw [polynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f, weight]
    rw [show w + (k:ℂ) - 1 = (line t/2-1) + k by dsimp [w]; ring,
      Complex.cpow_add _ _ hz, Complex.cpow_natCast, mul_pow]
    ring
  have hterm (k : ℕ) : IntervalIntegrable (f k) volume 1 16 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith [hu.1]))).continuousWithinAt
  rw [integratedPoly, intervalIntegral.integral_congr hx, intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
  unfold primitive
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [f, intervalIntegral.integral_const_mul]
  have h := integral_cpow (a := (1:ℝ)) (b := 16) (r := w + k - 1)
    (Or.inl (by dsimp [w,line]; norm_num; positivity))
  rw [h, sub_add_cancel]
  push_cast
  rw [Complex.one_cpow]
  rw [Complex.cpow_add _ _ (by norm_num : (16 : ℂ) ≠ 0), Complex.cpow_natCast]
  rw [show -(16*(p:ℂ)) = 16*(-(p:ℂ)) by ring, mul_pow]
  dsimp [w]
  ring

/-- Rational sample heights used for the sign test. -/
def height (j : ℕ) : ℚ := j * (31415926536 : ℚ) / (2 * 6931471806)
private def realPart (L r : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 200, let a : ℚ := k + 1/4
    (-L)^k / k.factorial * a / (a^2+(r/2)^2)
private def imagPart (L r : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 200, let a : ℚ := k + 1/4
    (-L)^k / k.factorial * (-(r/2)) / (a^2+(r/2)^2)

private theorem primitive_parts (L r : ℚ) :
    (primitive (L : ℂ) (line (r : ℝ)/2)).re = ↑(realPart L r) ∧
    (primitive (L : ℂ) (line (r : ℝ)/2)).im = ↑(imagPart L r) := by
  have coeff (k : ℕ) : (-(L : ℂ))^k/k.factorial = ((((-L)^k/k.factorial : ℚ) : ℝ) : ℂ) := by
    push_cast; rfl
  constructor <;> simp only [primitive, realPart, imagPart, Complex.re_sum, Complex.im_sum, Rat.cast_sum] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> rw [coeff] <;>
    simp only [Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_div, zero_sub, Complex.normSq_apply] <;>
    simp [line, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- Rational approximation to the real completed-zeta value at a sample. -/
private def qheightBound (j : ℕ) : ℚ :=
  let r := height j
  2 * (((-1 : ℚ)^j) * 2 * realPart (16*p) r - realPart p r) - 1/(r^2+1/4)

private theorem boundary_phase (j : ℕ) (hj : j = 6 ∨ j = 7) :
    ‖(16 : ℂ) ^ (line (height j : ℝ) / 2) - 2 * (-1 : ℂ)^j‖ ≤ 1 / 1000000 := by
  let r : ℝ := height j
  have hlog : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have hangle : |2*r*Real.log 2 - j*Real.pi| ≤ 1/10000000 := by
    rcases hj with rfl | rfl <;> dsimp [r,height] <;> norm_num <;> apply abs_le.mpr <;>
      constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.pi_lt_d20, Real.pi_gt_d20]
  let phase (x : ℝ) := Complex.exp (I * (x : ℂ))
  have hdist (a b : ℝ) : ‖phase a - phase b‖ ≤ |a - b| := by
    have h : phase a = phase b * phase (a-b) := by
      unfold phase; rw [← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring
    rw [h, ← mul_sub_one, norm_mul]
    simpa [phase, Complex.norm_exp_I_mul_ofReal, Real.norm_eq_abs] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)
  have hpar : phase (j * Real.pi) = (-1 : ℂ)^j := by
    unfold phase
    push_cast
    rw [show I * ((j : ℂ) * (Real.pi : ℂ)) = (j : ℂ) * ((Real.pi : ℂ) * I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hexact : (16 : ℂ) ^ (line r / 2) = 2 * phase (2*r*Real.log 2) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (16:ℂ) ≠ 0)]
    have hg : Complex.log 16 = ((4 * Real.log 2 : ℝ) : ℂ) := by
      rw [← hlog, Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 16)]; norm_num
    rw [hg]
    have h : ((4 * Real.log 2 : ℝ) : ℂ) * (line r / 2) =
        (Real.log 2 : ℂ) + I * ((2*r*Real.log 2 : ℝ) : ℂ) := by push_cast; unfold line; ring
    rw [h, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    norm_num [phase]
  change ‖(16 : ℂ) ^ (line r / 2) - _‖ ≤ _
  rw [hexact, ← hpar, ← mul_sub, norm_mul]
  norm_num
  linarith [hdist (2*r*Real.log 2) (j*Real.pi)]

private theorem thetaMoment_conjugate (t : ℝ) :
    thetaMoment (1 - line t) = starRingEnd ℂ (thetaMoment (line t)) := by
  open scoped ComplexConjugate in
  have hs : 1 - line t = conj (line t) := by norm_num [line, Complex.conj_ofNat]; ring
  rw [hs, thetaMoment, thetaMoment, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have harg : (u : ℂ).arg ≠ Real.pi := by rw [Complex.arg_ofReal_of_nonneg (by linarith [show 1 < u from hu])]; exact Real.pi_ne_zero.symm
  open scoped ComplexConjugate in
  have hc : conj (line t) / 2 - 1 = conj (line t/2-1) := by simp [Complex.conj_ofNat]
  change (u:ℂ) ^ (_ / 2 - 1) * (theta u : ℂ) = _
  rw [hc, Complex.cpow_conj _ _ harg]
  simp

theorem completed_re (t : ℝ) :
    (completedRiemannZeta (line t)).re =
      2 * (thetaMoment (line t)).re - 1/(t^2 + 1/4) := by
  rw [completed_eq_thetaMoments, thetaMoment_conjugate]
  simp [line, Complex.normSq_apply, Complex.sub_re, Complex.add_re] ; ring_nf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem endpoint_arithmetic :
    qheightBound 6 < -1/100000 ∧ 1/200000 < qheightBound 7 ∧
    |realPart (16*p) (height 6)| + |imagPart (16*p) (height 6)| ≤ 1/10 ∧
    |realPart (16*p) (height 7)| + |imagPart (16*p) (height 7)| ≤ 1/10 := by
  decide +kernel

private theorem endpoint_error (j : ℕ) (hj : j = 6 ∨ j = 7) :
    |(completedRiemannZeta (line (height j : ℝ))).re - (qheightBound j : ℝ)| ≤ 9/2000000 := by
  let r := height j
  let w := line (r : ℝ)/2
  let B := primitive ((16*p : ℚ) : ℂ) w
  let A := primitive (p : ℂ) w
  let sign : ℚ := (-1)^j
  let ideal := (2 * (sign : ℂ)) * B - A
  have hBr : B.re = (realPart (16*p) r : ℝ) := (primitive_parts (16*p) r).1
  have hBi : B.im = (imagPart (16*p) r : ℝ) := (primitive_parts (16*p) r).2
  have hAr : A.re = (realPart p r : ℝ) := (primitive_parts p r).1
  have hB : ‖B‖ ≤ 1/10 := by
    refine (Complex.norm_le_abs_re_add_abs_im B).trans ?_
    rw [hBr, hBi]
    have hr : |realPart (16*p) r| + |imagPart (16*p) r| ≤ 1/10 := by
      rcases hj with rfl|rfl
      · exact endpoint_arithmetic.2.2.1
      · exact endpoint_arithmetic.2.2.2
    simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hr
  have hphase : ‖(16 : ℂ)^w - 2*(sign : ℂ)‖ ≤ 1/1000000 := by
    simpa only [sign, Rat.cast_pow, Rat.cast_neg, Rat.cast_one] using boundary_phase j hj
  have he : integratedPoly (r : ℝ) = (16:ℂ)^w*B-A := by
    simpa [w, B, A] using integrated_exact (r : ℝ)
  have hδ : ‖integratedPoly (r : ℝ) - ideal‖ ≤ (1/1000000)*(1/10) := by
    rw [he, show (16:ℂ)^w*B-A - ideal = ((16:ℂ)^w-2*(sign:ℂ))*B by dsimp [ideal]; ring, norm_mul]
    gcongr
  have hp := norm_triangle (thetaMoment (line (r : ℝ))) (integratedPoly (r : ℝ)) ideal
  have hreal := Complex.abs_re_le_norm (thetaMoment (line (r : ℝ)) - ideal)
  rw [Complex.sub_re] at hreal
  have hi : ideal.re = 2*(sign:ℝ)*realPart (16*p) r - realPart p r := by
    dsimp only [ideal]
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, hBr, hAr]
  have hq : (qheightBound j : ℝ) = 2*ideal.re - 1/((r:ℝ)^2+1/4) := by
    rw [hi]; dsimp only [qheightBound, sign, r]; push_cast; ring
  rw [hq, completed_re]
  change |2*(thetaMoment (line (r:ℝ))).re - _ - (2*ideal.re - _)| ≤ _
  have := moment_error (r : ℝ)
  obtain ⟨hl,hu⟩ := abs_le.mp hreal
  apply abs_le.mpr
  constructor <;> linarith

/-- Heights are computed from rational constants; the signs of the actual Hardy Z values
    follow from the theta integral and its proved error budget. -/
theorem bracket_signs :
    hardyZ ((height 6 : ℚ) : ℝ) < 0 ∧ 0 < hardyZ ((height 7 : ℚ) : ℝ) := by
  have h6 : (qheightBound 6 : ℝ) < -1/100000 := by exact_mod_cast endpoint_arithmetic.1
  have h7 : (1:ℝ)/200000 < (qheightBound 7 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr endpoint_arithmetic.2.1
  have h₆ := (abs_le.mp (endpoint_error 6 (Or.inl rfl))).2
  have h₇ := (abs_le.mp (endpoint_error 7 (Or.inr rfl))).1
  have hden (t : ℝ) : 0 < ‖Complex.Gammaℝ (line t)‖ :=
    norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num [line]))
  constructor
  · change (completedRiemannZeta (line _)).re / _ < 0
    exact div_neg_of_neg_of_pos (by linarith) (hden _)
  · change 0 < (completedRiemannZeta (line _)).re / _
    exact div_pos (by linarith) (hden _)

/-- Opposite strict signs certify the existence of a genuine zeta zero in the open
    bracket. Uniqueness, multiplicity and completeness are separate obligations. -/
theorem exists_zero_of_signs {a b : ℚ} (hab : a < b) (ha : 0 ≤ a)
    (h : (hardyZ a < 0 ∧ 0 < hardyZ b) ∨ (hardyZ b < 0 ∧ 0 < hardyZ a)) :
    ∃ z : ℂ, z.re = 1 / 2 ∧ (a : ℝ) < z.im ∧ z.im < (b : ℝ) ∧
      0 < z.im ∧ riemannZeta z = 0 := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  obtain ⟨t, ht, hzt⟩ : (0 : ℝ) ∈ hardyZ '' Ioo (a : ℝ) (b : ℝ) := by
    rcases h with hp | hn
    · exact intermediate_value_Ioo hab' continuous_hardyZ.continuousOn hp
    · exact intermediate_value_Ioo' hab' continuous_hardyZ.continuousOn hn
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨1 / 2 + (t : ℂ) * I, ?_, ?_, ?_, ?_, (hardyZ_eq_zero_iff t).mp hzt⟩ <;>
    simp [ht.1, ht.2, lt_of_le_of_lt ha' ht.1]

/-- A nontrivial zero inside a rational bracket in the band (13,16], with real part 1/2.
    This certifies existence and does not count the other zeros of the band. -/
theorem exists_critical_zero :
    ∃ z : ℂ, IsZeroInBand 13 16 z ∧ z.re = 1/2 ∧
      (height 6 : ℝ) < z.im ∧ z.im < (height 7 : ℝ) := by
  have hab : height 6 < height 7 := by decide +kernel
  have ha : 0 ≤ height 6 := by decide +kernel
  obtain ⟨z,hre,hlo,hhi,_,hz⟩ := exists_zero_of_signs hab ha (Or.inl bracket_signs)
  have hl : (13:ℝ) < height 6 := by norm_num [height]
  have hu : (height 7 : ℝ) < 16 := by norm_num [height]
  exact ⟨z, ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, hl.trans hlo,
    (hhi.trans hu).le,hz⟩,hre,hlo,hhi⟩

private theorem exp_neg_three_le : Real.exp (-3) ≤ 1/20 := by
  have h : Real.exp (-1) ≤ (368:ℝ)/1000 := by linarith [Real.exp_neg_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le h 3
  rw [show (-3:ℝ) = (3:ℕ) * (-1:ℝ) by norm_num, Real.exp_nat_mul]
  exact hp.trans (by norm_num)

private theorem theta_majorant {u : ℝ} (hu : 1 ≤ u) :
    |theta u| ≤ 11/10 * Real.exp (-3 * u) := by
  obtain ⟨hlo, hhi⟩ := theta_truncation 1 hu
  simp [term] at hlo hhi
  have hu0 : 0 ≤ u := by linarith
  have hgauss : Real.exp (-Real.pi * u) ≤ Real.exp (-3 * u) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hu0])
  have hextra : Real.exp (-Real.pi * 4 * u) ≤ Real.exp (-3*u) * (1/20) := by
    calc
      _ ≤ Real.exp (-3*u + -3) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hu0])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left exp_neg_three_le (Real.exp_pos _).le
  simp only [neg_mul] at hgauss hextra ⊢
  ring_nf at hhi hlo hextra hgauss ⊢
  rw [abs_of_nonneg ((Real.exp_pos _).le.trans hlo)]
  linarith

private theorem strip_moment_bound {s : ℂ} (hs : s.re ≤ 1) :
    ‖thetaMoment s‖ ≤ 11/600 := by
  have dom := (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0) 1).const_mul (11/10 : ℝ)
  have H := norm_integral_le_of_norm_le (f := fun u : ℝ => (u : ℂ) ^ (s/2-1) * (theta u : ℂ)) dom (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 1 ≤ u := le_of_lt hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hu'
      (by simp [Complex.div_ofNat_re]; linarith))).trans (theta_majorant hu'))
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0)] at H
  refine H.trans ?_
  norm_num
  linarith [exp_neg_three_le]

private theorem strip_norm_bound {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (hil : -5 ≤ s.im) (hiu : s.im ≤ 5) : ‖s‖ ≤ 51/10 := by
  have h := Complex.sq_norm s
  rw [Complex.normSq_apply] at h
  nlinarith [mul_nonneg hlo (sub_nonneg.mpr hhi), mul_nonneg (by linarith : 0 ≤ s.im + 5) (sub_nonneg.mpr hiu), norm_nonneg s]

/-- In the entire critical strip up to height five the pole term dominates both theta moments. -/
theorem no_zero_up_to_five {s : ℂ} : ¬ IsZeroInBand 0 5 s := by
  rintro ⟨hr, hr', hi, hi', hz⟩
  norm_num at hi hi'
  have hs : s ≠ 0 := fun h => by simp [h] at hr
  have hc : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hcomplete := (div_eq_zero_iff.mp hz).resolve_right (Gammaℝ_ne_zero_of_re_pos hr)
  rw [completed_eq_thetaMoments] at hcomplete
  have inv_identity : (thetaMoment s + thetaMoment (1-s)) * s * (1-s) = 1 := by
    field_simp [hs, hc] at hcomplete
    linear_combination hcomplete
  have bound := congrArg norm inv_identity
  rw [norm_mul, norm_mul, norm_one] at bound
  have hsum := (norm_add_le (thetaMoment s) (thetaMoment (1-s))).trans
    (add_le_add (strip_moment_bound hr'.le) (strip_moment_bound (by simp; linarith : (1-s).re ≤ 1)))
  have hsn := strip_norm_bound hr.le hr'.le (by linarith) hi'
  have hcn : ‖1-s‖ ≤ 51/10 := strip_norm_bound (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith)
  have : ‖thetaMoment s + thetaMoment (1-s)‖ * ‖s‖ * ‖1-s‖ ≤
      (11/600 + 11/600) * (51/10) * (51/10) := by gcongr
  linarith

theorem valid_empty_up_to_five : ValidZeroList 0 5 [] := by
  refine ⟨fun s h => (no_zero_up_to_five h).elim, .nil, ?_, ?_⟩
  · simp
  · intro s h
    exact (no_zero_up_to_five h).elim
/-- The certified empty prefix lets a zero enumerator start its search above five. -/
theorem valid_from_five {H : ℕ} {boxes : List ZeroBox} (h : ValidZeroList 5 H boxes) :
    ValidZeroList 0 H boxes := by
  have same : IsZeroInBand 0 H = IsZeroInBand 5 H := by
    funext z
    apply propext
    constructor
    · rintro ⟨hr, hr', hi, hi', hz⟩
      refine ⟨hr, hr', ?_, hi', hz⟩
      exact lt_of_not_ge fun low => no_zero_up_to_five ⟨hr, hr', hi, low, hz⟩
    · rintro ⟨hr, hr', hi, hi', hz⟩
      exact ⟨hr, hr', (by norm_num : ((0:ℕ):ℝ) ≤ (5:ℕ)).trans_lt hi, hi', hz⟩
  simpa only [ValidZeroList, CriticalLineOn, same] using h

end
end Buthe.HardyZero
