import Buthe.HardyZero
import Buthe.StageTwo.ThetaConstants
import Mathlib.Data.Rat.Floor

namespace Buthe.StageTwo.ThetaEvaluation

open Complex Finset MeasureTheory Set
open Buthe.HardyZero ThetaConstants
open scoped Real

/-!
The four Gaussian modes below suffice for Q80 certificates near the first
zero. The analytic error is uniform in height, and the remaining numerical
guards are rational inequalities checked separately for each endpoint.
-/

private def termCount : ℕ := 400
private def frequency (j : Fin 4) : ℕ := (j.val + 1)^2

private def cutExponent (j : Fin 4) : ℕ :=
  match j.val with
  | 0 => 5
  | 1 => 3
  | 2 => 2
  | _ => 1

private def cutoff (j : Fin 4) : ℕ := 2 ^ cutExponent j

private theorem cutoff_bounds (j : Fin 4) :
    1 ≤ cutoff j ∧ cutoff j ≤ 32 ∧ 32 ≤ frequency j * cutoff j ∧
      frequency j * cutoff j ≤ 36 ∧ cutExponent j ≤ 5 := by
  fin_cases j <;> decide +kernel

private noncomputable def gaussian (u : ℝ) := Real.exp (-Real.pi * u)
private noncomputable def mode (j : Fin 4) (u : ℝ) := gaussian (frequency j * u)
private noncomputable def polynomial (u : ℝ) : ℂ :=
  ∑ n ∈ range termCount, (-(piApprox : ℂ) * (u : ℂ))^n / n.factorial

private theorem norm_sub_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem exp_nonpos_lipschitz {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a-b| := by
  suffices ordered : ∀ {x y : ℝ}, x ≤ y → y ≤ 0 →
      |Real.exp x - Real.exp y| ≤ |x-y| by
    rcases le_total a b with h | h
    · exact ordered h hb
    · simpa only [abs_sub_comm] using ordered h ha
  intro x y hxy hy
  have hg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, sub_add_cancel] at hg
  have hsmall := Real.exp_le_one_iff.mpr hy
  have step := mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [hg, step]

private theorem gaussian_polynomial {u : ℝ} (u0 : 0 ≤ u) (u36 : u ≤ 36) :
    ‖(gaussian u : ℂ) - polynomial u‖ ≤ 1/10^38 := by
  have p0 : 0 < (piApprox : ℝ) := by norm_num [piApprox]
  let z : ℂ := -(piApprox : ℂ) * (u : ℂ)
  have zn : ‖z‖ ≤ 114 := by
    rw [show z = ((-(piApprox : ℝ)*u : ℝ) : ℂ) by simp [z],
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p0.le) u0)]
    norm_num [piApprox]
    linarith
  have h := Complex.exp_bound' (x := z) (n := termCount) (by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [termCount]
    linarith)
  have ht : ‖Complex.exp z - polynomial u‖ ≤ 1/10^40 := by
    refine h.trans ((show ‖z‖ ^ termCount / termCount.factorial * 2 ≤
        (114:ℝ)^termCount / termCount.factorial * 2 by gcongr).trans ?_)
    have budget : (114:ℚ)^termCount / termCount.factorial * 2 ≤ 1/10^40 := by
      decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr budget
  have herr : ‖(gaussian u : ℂ) - Complex.exp z‖ ≤ 36/10^40 := by
    have h := exp_nonpos_lipschitz (a := -Real.pi*u) (b := -(piApprox : ℝ)*u)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) u0)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p0.le) u0)
    rw [show -Real.pi*u - -(piApprox : ℝ)*u = -(Real.pi-(piApprox : ℝ))*u by ring,
      abs_mul, abs_neg, abs_of_nonneg u0] at h
    have cap := mul_le_mul pi_error u36 u0 (by positivity)
    rw [show z = ((-(piApprox : ℝ)*u : ℝ) : ℂ) by simp [z], ← Complex.ofReal_exp,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans (cap.trans_eq (by ring))
  exact (norm_sub_triangle _ (Complex.exp z) _).trans ((add_le_add herr ht).trans (by norm_num))

private theorem exp_int_bound (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (37/100 : ℝ)^n := by
  rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) _

private theorem mode_dom (j : Fin 4) {u : ℝ} (u0 : 0 ≤ u) :
    |mode j u| ≤ 1 * Real.exp (-(3*(frequency j : ℝ))*u) := by
  rw [mode, gaussian, abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
  have h := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (mul_nonneg (Nat.cast_nonneg (frequency j)) u0)
  linarith only [show 0 ≤ (Real.pi-3)*((frequency j : ℝ)*u) from h]

private noncomputable def fullMode (t : ℝ) (j : Fin 4) : ℂ :=
  ∫ u in Ioi 1, weighted t (mode j) u
private noncomputable def block (t : ℝ) (j : Fin 4) : ℂ :=
  ∫ u : ℝ in 1..(cutoff j : ℝ), weight t u * polynomial (frequency j * u)

private theorem mode_integrable (t : ℝ) (j : Fin 4) {B : ℝ} (hB : 1 ≤ B) :
    IntegrableOn (weighted t (mode j)) (Ioi B) := by
  have hj : (0 : ℝ) < frequency j := by unfold frequency; positivity
  exact weighted_int t hB (by unfold mode gaussian; fun_prop) (show 0 < 3*(frequency j : ℝ) by positivity)
    (fun _ (hu : B < _) => mode_dom j (by linarith))

private theorem block_error (t : ℝ) (j : Fin 4) :
    ‖fullMode t j - block t j‖ ≤ 1/10^36 := by
  let k : ℝ := frequency j
  let B : ℝ := cutoff j
  obtain ⟨hB, hB32, h32, h36, _⟩ := cutoff_bounds j
  have hb : 1 ≤ B := by dsimp only [B]; exact_mod_cast hB
  have hb32 : B ≤ 32 := by dsimp only [B]; exact_mod_cast hB32
  have hk : 1 ≤ k := by
    have : (1:ℕ) ≤ frequency j := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos j.val))
    dsimp only [k]
    exact_mod_cast this
  have k0 : 0 ≤ k := zero_le_one.trans hk
  have kpos : 0 < 3*k := mul_pos (by norm_num) (zero_lt_one.trans_le hk)
  have h32r : 32 ≤ k*B := by dsimp only [k,B]; exact_mod_cast h32
  have h36r : k*B ≤ 36 := by dsimp only [k,B]; exact_mod_cast h36
  have tail := weighted_bound t hb (f := mode j) (C := 1) (L := 3*k) (by positivity)
    (fun u (hu : B < u) => mode_dom j (by linarith))
  have ht : ‖∫ u in Ioi B, weighted t (mode j) u‖ ≤ 1/10^40 := by
    refine tail.trans ?_
    rw [one_mul]
    have E := (Real.exp_le_exp.mpr (by linarith only [h32r] : -(3*k)*B ≤ -96)).trans
      (by simpa only [Nat.cast_ofNat] using exp_int_bound 96)
    apply (div_le_iff₀ kpos).mpr
    have h3 : (3:ℝ) ≤ 3*k := by linarith only [hk]
    exact E.trans (by
      calc (37/100:ℝ)^96 ≤ (1/10^40)*3 := by norm_num
           _ ≤ (1/10^40)*(3*k) := by gcongr)
  have hw : ContinuousOn (weight t) (uIcc 1 B) := (weight_cont t).mono (by
    rw [uIcc_of_le hb]
    intro u hu
    exact lt_of_lt_of_le zero_lt_one hu.1)
  have hg : Continuous (fun u => ((mode j u : ℝ) : ℂ)) := by unfold mode gaussian; fun_prop
  have hp : Continuous (fun u => polynomial (k*u)) := by unfold polynomial; fun_prop
  have intervalError :
      ‖(∫ u : ℝ in 1..B, weighted t (mode j) u) - block t j‖ ≤ (1/10^38)*(B-1) := by
    change ‖(∫ u : ℝ in 1..B, weight t u * (mode j u : ℂ)) -
      (∫ u : ℝ in 1..B, weight t u * polynomial (k*u))‖ ≤ _
    have gInt : IntervalIntegrable (fun u => weight t u * (mode j u : ℂ)) volume 1 B :=
      (hw.mul hg.continuousOn).intervalIntegrable
    have pInt : IntervalIntegrable (fun u => weight t u * polynomial (k*u)) volume 1 B :=
      (hw.mul hp.continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub gInt pInt]
    have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := B)
      (f := fun u : ℝ => weight t u * ↑(mode j u) - weight t u * polynomial (k*u))
      (C := 1/10^38) (by
        intro u hu
        rw [uIoc_of_le hb] at hu
        rw [← mul_sub, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound t hu.1.le)).trans
          (gaussian_polynomial (mul_nonneg k0 (zero_le_one.trans hu.1.le))
            ((mul_le_mul_of_nonneg_left hu.2 k0).trans h36r)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hb)] using bound
  have decompose := intervalIntegral.integral_interval_add_Ioi
    (mode_integrable t j le_rfl) (mode_integrable t j hb)
  change ‖(∫ u in Ioi 1, weighted t (mode j) u) - block t j‖ ≤ _
  rw [← decompose, add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add intervalError ht).trans ?_)
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hb32 1) (by positivity : 0 ≤ (1:ℝ)/10^38)
  have finalBound : (1/10^40 : ℝ)+1/10^38*(32-1) ≤ 1/10^36 := by norm_num
  rw [add_comm]
  exact (add_le_add_right h (1/10^40 : ℝ)).trans finalBound

private noncomputable def omitted (u : ℝ) := theta u - ∑ j : Fin 4, mode j u

private theorem omitted_bound {u : ℝ} (hu : 1 ≤ u) :
    |omitted u| ≤ 2 * Real.exp (-75*u) := by
  obtain ⟨h0, h⟩ := theta_truncation 4 hu
  have eq : ∑ j : Fin 4, mode j u = ∑ n ∈ range 4, term u n := by
    calc
      _ = ∑ j : Fin 4, term u j.val := by
        apply sum_congr rfl
        intro j _
        unfold term mode gaussian frequency
        push_cast
        ring
      _ = _ := Fin.sum_univ_eq_sum_range (term u) 4
  rw [← eq] at h0 h
  change |theta u - ∑ j : Fin 4, mode j u| ≤ _
  rw [abs_of_nonneg h0]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  dsimp [term]
  have z := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (show 0 ≤ u by linarith)
  linarith

private theorem moment_error (t : ℝ) :
    ‖thetaMoment (line t) - ∑ j : Fin 4, block t j‖ ≤ 2/10^33 := by
  have tail := weighted_bound t (a := 1) le_rfl (f := omitted) (C := 2) (L := 75)
    (by norm_num) (fun u (hu : 1 < u) => omitted_bound hu.le)
  have tail_small : ‖∫ u in Ioi 1, weighted t omitted u‖ ≤ 1/10^33 := by
    have e := exp_int_bound 75
    norm_num at e tail
    linarith
  have continuous_omitted : ContinuousOn omitted (Ioi 0) := by
    unfold omitted
    refine theta_cont.sub (continuousOn_finsetSum _ fun j _ => ?_)
    unfold mode gaussian
    fun_prop
  have J := weighted_int t (a := 1) le_rfl continuous_omitted (L := 75) (C := 2)
    (by norm_num) (fun u (hu : 1 < u) => omitted_bound hu.le)
  have A (j : Fin 4) := mode_integrable t j le_rfl
  have decompose : thetaMoment (line t) =
      (∫ u in Ioi 1, weighted t omitted u) + ∑ j : Fin 4, fullMode t j := by
    simp only [fullMode, ← integral_finsetSum _ (fun j _ => A j),
      ← integral_add J (integrable_finsetSum _ (fun j _ => A j))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp [weighted, omitted, mul_sub, mul_sum, weight]
  rw [decompose, add_sub_assoc, ← sum_sub_distrib]
  have blocks := (norm_sum_le _ _).trans
    (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) => block_error t j)
  refine (norm_add_le ..).trans ((add_le_add tail_small blocks).trans ?_)
  norm_num

private noncomputable def primitive (L w : ℂ) : ℂ :=
  ∑ n ∈ range termCount, (-L)^n / (n.factorial : ℂ) / (w + n)

private theorem integrated_exact (t : ℝ) (j : Fin 4) :
    block t j =
      (cutoff j : ℂ) ^ (line t/2) * primitive ((cutoff j : ℂ) * (frequency j : ℂ) * (piApprox : ℂ)) (line t/2)
        - primitive ((frequency j : ℂ) * (piApprox : ℂ)) (line t/2) := by
  let K : ℝ := frequency j
  let B : ℝ := cutoff j
  have hb : 1 ≤ B := by dsimp only [B]; exact_mod_cast (cutoff_bounds j).1
  let w := line t/2
  let f (n : ℕ) (u : ℝ) := ((-((K : ℂ)*(piApprox : ℂ)))^n/n.factorial) * ((u : ℂ) ^ (w + n - 1))
  have hx (u : ℝ) (hu : u ∈ uIcc 1 B) :
      weight t u * polynomial (K*u) = ∑ n ∈ range termCount, f n u := by
    rw [uIcc_of_le hb] at hu
    have hz : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    rw [polynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [f, weight]
    rw [show w + (n:ℂ) - 1 = (line t/2-1) + n by dsimp [w]; ring,
      Complex.cpow_add _ _ hz, Complex.cpow_natCast]
    push_cast
    rw [show -(piApprox : ℂ)*((K:ℂ)*u) = (-((K:ℂ)*(piApprox:ℂ)))*u by ring, mul_pow]
    ring
  have hterm (n : ℕ) : IntervalIntegrable (f n) volume 1 B := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [uIcc_of_le hb] at hu
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith [hu.1]))).continuousWithinAt
  change (∫ u : ℝ in 1..B, weight t u * polynomial (K*u)) =
    (B : ℂ)^w * primitive ((B : ℂ)*(K : ℂ)*(piApprox : ℂ)) w - primitive ((K : ℂ)*(piApprox : ℂ)) w
  rw [intervalIntegral.integral_congr hx, intervalIntegral.integral_finsetSum (fun n _ => hterm n)]
  unfold primitive
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [f, intervalIntegral.integral_const_mul]
  have h := integral_cpow (a := (1:ℝ)) (b := B) (r := w + n - 1)
    (Or.inl (by dsimp [w,line]; norm_num; positivity))
  rw [h, sub_add_cancel]
  push_cast
  rw [Complex.one_cpow,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith) : (B : ℂ) ≠ 0), Complex.cpow_natCast,
    show -((B:ℂ)*(K:ℂ)*(piApprox:ℂ)) = B*(-((K:ℂ)*(piApprox:ℂ))) by ring, mul_pow]
  ring

/-- Round each term separately to a common dyadic grid. This keeps the
    exact sum from accumulating distinct rational denominators. -/
private def gridScale : ℚ := 2^192
private def rounded (q : ℚ) : ℚ := (⌊q*gridScale⌋ : ℚ) / gridScale

private theorem rounded_sum_error (n : ℕ) (f : ℕ → ℚ) :
    |(∑ i ∈ range n, (f i : ℝ)) - ((∑ i ∈ range n, rounded (f i) : ℚ) : ℝ)| ≤
      (n : ℝ)/(gridScale : ℝ) := by
  have step (q : ℚ) : |(q : ℝ) - (rounded q : ℝ)| ≤ 1/(gridScale : ℝ) := by
    have pos : 0 < gridScale := by norm_num [gridScale]
    have low : rounded q ≤ q := (div_le_iff₀ pos).mpr (Int.floor_le (q*gridScale))
    have high : q - rounded q ≤ 1/gridScale := by
      apply (le_div_iff₀ pos).mpr
      rw [sub_mul, rounded, div_mul_cancel₀ _ pos.ne']
      linarith only [Int.lt_floor_add_one (q*gridScale)]
    have bound : |q - rounded q| ≤ 1/gridScale := by
      rwa [abs_of_nonneg (sub_nonneg.mpr low)]
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr bound
  rw [Rat.cast_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => step (f i)).trans ?_)
  simp [div_eq_mul_inv]

private def primitiveReTerm (L r : ℚ) (n : ℕ) : ℚ :=
  let a : ℚ := n+1/4
  (-L)^n / n.factorial * a / (a^2+(r/2)^2)

private def primitiveImTerm (L r : ℚ) (n : ℕ) : ℚ :=
  let a : ℚ := n+1/4
  (-L)^n / n.factorial * (-(r/2)) / (a^2+(r/2)^2)

private def primitiveRe (L r : ℚ) : ℚ :=
  ∑ n ∈ range termCount, rounded (primitiveReTerm L r n)

private def primitiveIm (L r : ℚ) : ℚ :=
  ∑ n ∈ range termCount, rounded (primitiveImTerm L r n)

private noncomputable def primitiveApprox (L r : ℚ) : ℂ :=
  ⟨(primitiveRe L r : ℝ), (primitiveIm L r : ℝ)⟩

private theorem primitive_error (L r : ℚ) :
    ‖primitive (L : ℂ) (line (r : ℝ)/2) - primitiveApprox L r‖ ≤ 1/10^40 := by
  have coeff (n : ℕ) : (-(L : ℂ))^n/n.factorial = ((((-L)^n/n.factorial : ℚ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have parts :
      (primitive (L : ℂ) (line (r : ℝ)/2)).re =
        ∑ n ∈ range termCount, (primitiveReTerm L r n : ℝ) ∧
      (primitive (L : ℂ) (line (r : ℝ)/2)).im =
        ∑ n ∈ range termCount, (primitiveImTerm L r n : ℝ) := by
    constructor <;> simp only [primitive, Complex.re_sum, Complex.im_sum] <;>
      apply sum_congr rfl <;> intro n _ <;> rw [coeff] <;>
      simp only [Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_div, zero_sub, Complex.normSq_apply] <;>
      simp [line, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
        primitiveReTerm, primitiveImTerm] <;> ring
  have bound := norm_le_abs_re_add_abs_im (primitive (L : ℂ) (line (r : ℝ)/2) - primitiveApprox L r)
  rw [Complex.sub_re, Complex.sub_im, parts.1, parts.2] at bound
  exact bound.trans ((add_le_add (rounded_sum_error termCount (primitiveReTerm L r))
    (rounded_sum_error termCount (primitiveImTerm L r))).trans (by norm_num [gridScale, termCount]))

private def phaseLength : ℕ := 160
private def axisRe (n : ℕ) : ℚ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0
private def axisIm (n : ℕ) : ℚ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private def phaseReTerm (q : ℚ) (n : ℕ) : ℚ := axisRe n * (q^n/n.factorial)
private def phaseImTerm (q : ℚ) (n : ℕ) : ℚ := axisIm n * (q^n/n.factorial)

private def phaseRe (q : ℚ) : ℚ := ∑ n ∈ range phaseLength, rounded (phaseReTerm q n)
private def phaseIm (q : ℚ) : ℚ := ∑ n ∈ range phaseLength, rounded (phaseImTerm q n)
private noncomputable def phaseApprox (q : ℚ) : ℂ := ⟨(phaseRe q : ℝ), (phaseIm q : ℝ)⟩

private noncomputable def wave (t : ℝ) : ℂ := Complex.exp (I*(t : ℂ))

private theorem wave_lip (s t : ℝ) : ‖wave s - wave t‖ ≤ |s-t| := by
  have eq : wave s = wave t * wave (s-t) := by
    unfold wave
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [eq, ← mul_sub_one, norm_mul]
  simpa [wave, Complex.norm_exp_I_mul_ofReal, Real.norm_eq_abs] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=s-t)

private theorem phase_error (q : ℚ) (hq : |(q : ℝ)| ≤ 27) :
    ‖wave q - phaseApprox q‖ ≤ 1/10^39 := by
  let w : ℂ := I*(q : ℂ)
  let seriesSum : ℂ := ∑ n ∈ range phaseLength, w^n/n.factorial
  have hn : ‖w‖ ≤ 27 := by simpa [w, norm_mul] using hq
  have taylor : ‖wave q - seriesSum‖ ≤ 1/10^40 := by
    have h := Complex.exp_bound' (x := w) (n := phaseLength) (by
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num [phaseLength]
      linarith)
    have budget : (27:ℚ)^phaseLength / phaseLength.factorial * 2 ≤ 1/10^40 := by
      decide +kernel
    have br : (27:ℝ)^phaseLength / phaseLength.factorial * 2 ≤ 1/10^40 := by
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr budget
    exact h.trans ((show ‖w‖ ^ phaseLength / phaseLength.factorial * 2 ≤
      (27:ℝ)^phaseLength / phaseLength.factorial * 2 by gcongr).trans br)
  have axis (n : ℕ) : I^n = (axisRe n : ℂ) + (axisIm n : ℂ)*I := by
    rw [I_pow_eq_pow_mod]
    rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h <;>
      norm_num [axisRe,axisIm,h,I_sq,pow_succ]
  have terms (n : ℕ) :
      w^n/n.factorial = ⟨(phaseReTerm q n : ℝ), (phaseImTerm q n : ℝ)⟩ := by
    rw [show w^n = I^n * (q : ℂ)^n by dsimp only [w]; rw [mul_pow], axis]
    have qCast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
    rw [qCast, ← Complex.ofReal_pow]
    apply Complex.ext <;>
      simp only [phaseReTerm, phaseImTerm, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        Complex.div_natCast_re, Complex.div_natCast_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.ratCast_re, Complex.ratCast_im] <;> ring
  have parts : seriesSum.re = ∑ n ∈ range phaseLength, (phaseReTerm q n : ℝ) ∧
      seriesSum.im = ∑ n ∈ range phaseLength, (phaseImTerm q n : ℝ) := by
    constructor <;> simp only [seriesSum, Complex.re_sum, Complex.im_sum, terms]
  have round := norm_le_abs_re_add_abs_im (seriesSum - phaseApprox q)
  rw [Complex.sub_re, Complex.sub_im, parts.1, parts.2] at round
  have roundBound : ‖seriesSum - phaseApprox q‖ ≤ 1/10^40 :=
    round.trans ((add_le_add (rounded_sum_error phaseLength (phaseReTerm q))
      (rounded_sum_error phaseLength (phaseImTerm q))).trans (by norm_num [gridScale, phaseLength]))
  exact (norm_sub_triangle _ seriesSum _).trans ((add_le_add taylor roundBound).trans (by norm_num))

/-- Polar form of the endpoint factor when the integration limit is (2^e). -/
private theorem dyadic_power (e : ℕ) (t : ℝ) :
    ((2 : ℂ)^e)^(line t/2) =
      (((2 : ℝ)^(1/4 : ℝ))^e : ℝ) * wave ((e : ℝ)/2*t*Real.log 2) := by
  let b : ℝ := (2:ℝ)^e
  have bp : 0 < b := by dsimp only [b]; positivity
  have bc : (b : ℂ) = (2:ℂ)^e := by push_cast [b]; rfl
  rw [← bc, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr bp.ne'),
    ← Complex.ofReal_log bp.le]
  have hlog : Real.log b = (e:ℝ)*Real.log 2 := Real.log_pow 2 e
  have amp : ((2:ℝ)^(1/4 : ℝ))^e =
      Real.exp ((e : ℝ)*(Real.log 2 * (1/4))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_nat_mul]
  rw [hlog, amp, wave, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold line
  push_cast
  ring

private def phaseInput (e : ℕ) (r : ℚ) : ℚ := (e : ℚ)/2*r*logTwoApprox

private theorem dyadic_power_error (e : ℕ) (he : e ≤ 5) (r : ℚ)
    (r0 : (0 : ℝ) ≤ r) (r15 : (r : ℝ) ≤ 15) :
    ‖((2 : ℂ)^e)^(line (r : ℝ)/2) -
      (fourthRootTwoApprox^e : ℂ)*phaseApprox (phaseInput e r)‖ ≤ 1/10^35 := by
  let a : ℝ := (2 : ℝ)^(1/4 : ℝ)
  let d : ℝ := fourthRootTwoApprox
  let θ : ℝ := (e : ℝ)/2*(r : ℝ)*Real.log 2
  let q := phaseInput e r
  have e5 : (e : ℝ) ≤ 5 := by exact_mod_cast he
  have e0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg _
  have Lpos : 0 ≤ (logTwoApprox : ℝ) := by norm_num [logTwoApprox]
  have Lcap : (logTwoApprox : ℝ) ≤ 7/10 := by norm_num [logTwoApprox]
  have sCap : (e : ℝ)/2*(r : ℝ) ≤ 75/2 :=
    (mul_le_mul (show (e : ℝ)/2 ≤ 5/2 by linarith only [e5]) r15 r0 (by norm_num)).trans_eq (by ring)
  have s0 : 0 ≤ (e : ℝ)/2*(r : ℝ) := by positivity
  have qCast : (q : ℝ) = (e : ℝ)/2*(r : ℝ)*(logTwoApprox : ℝ) := by push_cast [q, phaseInput]; rfl
  have q27 : |(q : ℝ)| ≤ 27 := by
    rw [qCast, abs_of_nonneg (mul_nonneg s0 Lpos)]
    exact (mul_le_mul sCap Lcap Lpos (by norm_num)).trans (by norm_num)
  have waveClose : ‖wave θ - phaseApprox q‖ ≤ 50/10^40 := by
    have argClose : |θ - (q : ℝ)| ≤ (75/2)/10^40 := by
      rw [qCast, show θ - (e : ℝ)/2*(r : ℝ)*(logTwoApprox : ℝ) =
          ((e : ℝ)/2*(r : ℝ))*(Real.log 2-(logTwoApprox : ℝ)) by dsimp only [θ]; ring,
        abs_mul, abs_of_nonneg s0]
      exact (mul_le_mul sCap log_two_error (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (norm_sub_triangle _ (wave q) _).trans
      ((add_le_add ((wave_lip _ _).trans argClose) (phase_error q q27)).trans (by norm_num))
  have d0 : 0 ≤ d := by norm_num [d, fourthRootTwoApprox]
  have d2 : d ≤ 2 := by norm_num [d, fourthRootTwoApprox]
  have a0 : 0 ≤ a := by dsimp only [a]; positivity
  have fourthError : |a-d| ≤ 1/10^40 := fourth_root_error
  have a2 : a ≤ 2 := by
    have h : d + 1/10^40 ≤ 2 := by norm_num [d,fourthRootTwoApprox]
    linarith only [(abs_le.mp fourthError).2, h]
  have ampClose : |a^e-d^e| ≤ 160/10^40 := by
    refine (abs_pow_sub_pow_le (a := a) (b := d) (n := e)).trans ?_
    have baseCap : max |a| |d| ≤ 2 := by
      rw [abs_of_nonneg a0, abs_of_nonneg d0]
      exact max_le a2 d2
    have powCap : (max |a| |d|)^(e-1) ≤ (2:ℝ)^5 :=
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) baseCap _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1 := mul_le_mul fourthError e5 e0 (by positivity)
    exact (mul_le_mul h1 powCap (by positivity) (by positivity)).trans_eq (by ring)
  have dPow : d^e ≤ 32 :=
    (pow_le_pow_left₀ d0 d2 _).trans ((pow_le_pow_right₀ (by norm_num) he).trans_eq (by norm_num))
  have normWave : ‖wave θ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have pEq : ((2 : ℂ)^e)^(line (r : ℝ)/2) = ((a^e : ℝ):ℂ) * wave θ := dyadic_power e r
  have dEq : (fourthRootTwoApprox^e : ℂ) = ((d^e : ℝ):ℂ) := by push_cast [d]; rfl
  rw [pEq, dEq, show ((a^e : ℝ):ℂ)*wave θ - ((d^e : ℝ):ℂ)*phaseApprox q =
    (((a^e-d^e : ℝ):ℂ))*wave θ + ((d^e : ℝ):ℂ)*(wave θ-phaseApprox q) by push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, normWave, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg d0 _)]
  exact (add_le_add ampClose (mul_le_mul dPow waveClose (norm_nonneg _) (by norm_num))).trans (by norm_num)

private def primitiveInput (j : Fin 4) : ℚ := (frequency j : ℚ)*piApprox
private def upperInput (j : Fin 4) : ℚ := (cutoff j : ℚ)*primitiveInput j

private def approxRe (e : ℕ) (r : ℚ) : ℚ :=
  fourthRootTwoApprox^e * phaseRe (phaseInput e r)
private def approxIm (e : ℕ) (r : ℚ) : ℚ :=
  fourthRootTwoApprox^e * phaseIm (phaseInput e r)

private def blockEstimate (r : ℚ) (j : Fin 4) : ℚ :=
  approxRe (cutExponent j) r * primitiveRe (upperInput j) r -
    approxIm (cutExponent j) r * primitiveIm (upperInput j) r - primitiveRe (primitiveInput j) r

/-- The rational approximation to the real part of the completed zeta function. -/
def estimate (r : ℚ) : ℚ :=
  2*(∑ j : Fin 4, blockEstimate r j) - 1/(r^2+1/4)

/-- A guard for the modulus of the computed primitive at the upper limit.
    It is checked on the same exact rational input as the endpoint estimate. -/
def primitiveSizeOK (r : ℚ) : Prop :=
  ∀ j : Fin 4, |primitiveRe (upperInput j) r| + |primitiveIm (upperInput j) r| ≤ 1
deriving Decidable

private theorem block_estimate_error (r : ℚ) (r0 : (0 : ℝ) ≤ r) (r15 : (r : ℝ) ≤ 15)
    (size : primitiveSizeOK r) (j : Fin 4) :
    |(block (r:ℝ) j).re - (blockEstimate r j : ℝ)| ≤ 1/10^34 := by
  let B : ℕ := cutoff j
  let W := line (r : ℝ)/2
  let V := primitive (upperInput j : ℂ) W
  let A := primitive (primitiveInput j : ℂ) W
  let V' := primitiveApprox (upperInput j) r
  let A' := primitiveApprox (primitiveInput j) r
  let Q := (B : ℂ)^W
  let P := (fourthRootTwoApprox^cutExponent j : ℂ)*phaseApprox (phaseInput (cutExponent j) r)
  have ve : ‖V-V'‖ ≤ 1/10^40 := primitive_error _ _
  have ae : ‖A-A'‖ ≤ 1/10^40 := primitive_error _ _
  have vp : ‖V'‖ ≤ 1 := by
    refine (norm_le_abs_re_add_abs_im V').trans ?_
    change |(primitiveRe (upperInput j) r : ℝ)| + |(primitiveIm (upperInput j) r : ℝ)| ≤ 1
    simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (size j)
  have qe : ‖Q-P‖ ≤ 1/10^35 := by
    have h := dyadic_power_error (cutExponent j) (cutoff_bounds j).2.2.2.2 r r0 r15
    simpa only [Q, P, B, W, cutoff, Nat.cast_pow, Nat.cast_ofNat] using h
  have qnorm : ‖Q‖ ≤ 32 := by
    have b1 : (1 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (cutoff_bounds j).1
    have b32 : (B : ℝ) ≤ 32 := by dsimp only [B]; exact_mod_cast (cutoff_bounds j).2.1
    have qCast : (B : ℂ) = ((B : ℝ) : ℂ) := by norm_cast
    dsimp only [Q]
    rw [qCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le b1)]
    exact (Real.rpow_le_rpow_of_exponent_le b1 (by norm_num [W,line,Complex.div_ofNat_re] :
      W.re ≤ 1)).trans ((Real.rpow_one _).le.trans b32)
  have identity : block (r : ℝ) j = Q*V-A := by
    rw [integrated_exact]
    push_cast [Q, V, A, B, W, upperInput, primitiveInput]
    ring
  have numeric : (P*V'-A').re = (blockEstimate r j : ℝ) := by
    simp [P,V',A',phaseApprox,primitiveApprox,blockEstimate,approxRe,approxIm, Complex.mul_re,
      Complex.mul_im, Complex.sub_re]
    have pi : (((fourthRootTwoApprox : ℂ)^cutExponent j)).im = 0 := by
      rw [show (fourthRootTwoApprox : ℂ) = ((fourthRootTwoApprox : ℝ):ℂ) by norm_cast,
        ← Complex.ofReal_pow, Complex.ofReal_im]
    have pr : (((fourthRootTwoApprox : ℂ)^cutExponent j)).re = (fourthRootTwoApprox : ℝ)^cutExponent j := by
      rw [show (fourthRootTwoApprox : ℂ) = ((fourthRootTwoApprox : ℝ):ℂ) by norm_cast,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [pi,pr]
    ring
  rw [identity, ← numeric, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show Q*V-A-(P*V'-A') = Q*(V-V') + (Q-P)*V' - (A-A') by ring]
  have leftA : ‖Q*(V-V')‖ ≤ 32*(1/10^40) := by
    rw [norm_mul]
    exact mul_le_mul qnorm ve (norm_nonneg _) (by norm_num)
  have leftB : ‖(Q-P)*V'‖ ≤ (1/10^35)*1 := by
    rw [norm_mul]
    exact mul_le_mul qe vp (norm_nonneg _) (by norm_num)
  have left := (norm_add_le (Q*(V-V')) ((Q-P)*V')).trans (add_le_add leftA leftB)
  exact (norm_sub_le _ _).trans ((add_le_add left ae).trans (by norm_num))

/-- The checked rational value isolates the sign of the completed zeta
    at any supplied rational height in the supported range. -/
theorem estimate_error (r : ℚ) (r0 : (0 : ℝ) ≤ r) (r15 : (r : ℝ) ≤ 15)
    (size : primitiveSizeOK r) :
    |(completedRiemannZeta (line (r:ℝ))).re - (estimate r : ℝ)| ≤ 1/10^32 := by
  have moment := (Complex.abs_re_le_norm (thetaMoment (line (r : ℝ)) -
    ∑ j : Fin 4, block r j)).trans (moment_error r)
  rw [Complex.sub_re, Complex.re_sum] at moment
  have blocks : |(∑ j : Fin 4, (block r j).re) - ∑ j : Fin 4, (blockEstimate r j : ℝ)| ≤ 4/10^34 := by
    rw [← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun j _ => block_estimate_error r r0 r15 size j).trans ?_)
    norm_num
  rw [completed_re]
  push_cast [estimate]
  rw [show 2*(thetaMoment (line (r:ℝ))).re - 1/((r:ℝ)^2+1/4) -
      (2*(∑ j : Fin 4, (blockEstimate r j : ℝ)) - 1/((r:ℝ)^2+1/4)) =
      2*((thetaMoment (line (r:ℝ))).re - ∑ j : Fin 4, (blockEstimate r j : ℝ)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ (∑ j : Fin 4, (block r j).re) _).trans
    (add_le_add moment blocks)) (by norm_num)).trans ?_
  norm_num

end Buthe.StageTwo.ThetaEvaluation
