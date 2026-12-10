import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Buthe.StageTwo.ThetaConstants

open Finset Filter
open scoped Topology

/-- Rational constants used by the theta-integral certificates. -/
def piApprox : ℚ := 31415926535897932384626433832795028841971 / 10^40
def logTwoApprox : ℚ := 6931471805599453094172321214581765680755 / 10^40
def fourthRootTwoApprox : ℚ := 11892071150027210667174999705604759152929 / 10^40

private def arctanPartial (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, (-1)^i * x^(2*i+1) / (2*i+1)

private theorem arctan_bounds (x : ℚ) (hx : 0 ≤ (x : ℝ)) (h1 : (x : ℝ) < 1) :
    (arctanPartial x 32 : ℝ) ≤ Real.arctan x ∧
      Real.arctan x ≤ (arctanPartial x 33 : ℝ) := by
  let f (n : ℕ) : ℝ := (x : ℝ)^(2*n+1) / (2*n+1)
  have anti : Antitone f := by
    intro m n h
    dsimp [f]
    have hm : 2*m+1 ≤ 2*n+1 := by omega
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx h1.le hm)
      (by positivity) (by exact_mod_cast hm)
  have conv : Tendsto (fun n ↦ ∑ i ∈ range n, (-1)^i * f i) atTop
      (𝓝 (Real.arctan x)) := by
    have hs := Real.hasSum_arctan (x := (x : ℝ)) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx])
    simpa only [f, mul_div_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hs.tendsto_sum_nat
  have cast_sum (n : ℕ) : (arctanPartial x n : ℝ) = ∑ i ∈ range n, (-1)^i * f i := by
    push_cast [arctanPartial, f]
    simp only [mul_div_assoc]
  rw [cast_sum, cast_sum]
  exact ⟨anti.alternating_series_le_tendsto conv 16, anti.tendsto_le_alternating_series conv 16⟩

theorem pi_error : |Real.pi - (piApprox : ℝ)| ≤ 1/10^40 := by
  have a := arctan_bounds (1/5) (by norm_num) (by norm_num)
  have b := arctan_bounds (1/239) (by norm_num) (by norm_num)
  have lower : piApprox - 1/10^40 ≤ 16 * arctanPartial (1/5) 32 - 4 * arctanPartial (1/239) 33 := by
    decide +kernel
  have upper : 16 * arctanPartial (1/5) 33 - 4 * arctanPartial (1/239) 32 ≤ piApprox + 1/10^40 := by
    decide +kernel
  have low := (Rat.cast_le (K := ℝ)).mpr lower
  have high := (Rat.cast_le (K := ℝ)).mpr upper
  have identity := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  push_cast at low high a b
  exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

private def logTwoPartial : ℚ := ∑ i ∈ range 150, (1/2 : ℚ)^(i+1)/(i+1)

theorem log_two_error : |Real.log 2 - (logTwoApprox : ℝ)| ≤ 1/10^40 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num) 150
  have e : Real.log (1-(1/2 : ℝ)) = -Real.log 2 := by
    rw [show (1-(1/2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]
  have cast_sum : (logTwoPartial : ℝ) = ∑ i ∈ range 150, (1/2 : ℝ)^(i+1)/(i+1) := by
    push_cast [logTwoPartial]
    rfl
  rw [← cast_sum, e, ← sub_eq_add_neg, abs_sub_comm, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  have d : |logTwoPartial - logTwoApprox| + (1/2)^150 ≤ (1/10^40 : ℚ) := by decide +kernel
  have dr := (Rat.cast_le (K := ℝ)).mpr d
  push_cast at dr
  have hb : (1/2 : ℝ)^(150+1)/(1-1/2) = (1/2)^150 := by rw [pow_succ]; ring
  rw [hb] at h
  exact (abs_sub_le (Real.log 2) (logTwoPartial : ℝ) (logTwoApprox : ℝ)).trans (by linarith)

theorem fourth_root_error :
    |(2 : ℝ) ^ (1/4 : ℝ) - (fourthRootTwoApprox : ℝ)| ≤ 1/10^40 := by
  have hr : (((2 : ℝ) ^ (1/4 : ℝ)) ^ (4 : ℕ)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hlo : (0 : ℝ) ≤ (fourthRootTwoApprox : ℝ)-1/10^40 := by norm_num [fourthRootTwoApprox]
  have hhi : (0 : ℝ) ≤ (fourthRootTwoApprox : ℝ)+1/10^40 := by norm_num [fourthRootTwoApprox]
  have boundL : ((fourthRootTwoApprox : ℝ)-1/10^40)^4 ≤ 2 := by norm_num [fourthRootTwoApprox]
  have boundU : (2 : ℝ) ≤ ((fourthRootTwoApprox : ℝ)+1/10^40)^4 := by norm_num [fourthRootTwoApprox]
  rw [← hr] at boundL boundU
  have p : 0 ≤ (2 : ℝ) ^ (1/4 : ℝ) := by positivity
  have l := (pow_le_pow_iff_left₀ hlo p (by decide : 4 ≠ 0)).mp boundL
  have u := (pow_le_pow_iff_left₀ p hhi (by decide : 4 ≠ 0)).mp boundU
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Buthe.StageTwo.ThetaConstants
