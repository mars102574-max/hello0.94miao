import Buthe.StageTwo.PlattGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic

/-! Error bounds for reusing one table of scaled-lambda samples at many Q80
endpoints. The interpolation formula and enclosures for the shared samples
must still be proved for the function being sampled. -/

namespace Buthe.StageTwo.PlattGrid

/-- With grid rate A and Gaussian width H, use a = πA and c = 1/(2H²). -/
noncomputable def weight (a c x : ℝ) : ℝ :=
  Real.exp (-c * x^2) * Real.sinc (a*x)

theorem abs_weight_le (a c x : ℝ) : |weight a c x| ≤ Real.exp (-c*x^2) := by
  rw [weight, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (a*x)) (Real.exp_pos _).le

/-- All off-grid weights in one stencil use the same sine at the
fractional cell offset. The exact-node branch also covers delta = 0. -/
theorem cell_weight (c delta : ℝ) (j : ℤ) :
    weight (Real.pi*16) c ((j-delta)/16) =
      if (j:ℝ) = delta then 1 else
        -Real.sin (Real.pi*delta) * ((-1:ℝ)^j * Real.exp (-c*((j-delta)/16)^2) /
          (Real.pi*((j:ℝ)-delta))) := by
  split
  · next h => rw [← h]; simp [weight]
  · next h =>
      have nz := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h)
      rw [weight, show Real.pi*16*((j-delta)/16) = Real.pi*((j:ℝ)-delta) by ring,
        Real.sinc_of_ne_zero nz]
      rw [show Real.pi*((j:ℝ)-delta) = j*Real.pi - Real.pi*delta by ring,
        Real.sin_int_mul_pi_sub]
      ring

/-- When an infinite row of samples is truncated, the absolute sum of its
omitted terms is bounded by a geometric series. The caller supplies a growth
bound for the actual samples. The first omitted point is at distance d. -/
theorem omittedTail (a c d h M g : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) (hg : 0 ≤ g)
    (ratio : g * Real.exp (-2*c*d*h) < 1) (sample : ℕ → ℝ)
    (growth : ∀ n, |sample n| ≤ M * g^n) :
    let term := fun n : ℕ => sample n * weight a c (d + n*h)
    Summable (fun n => |term n|) ∧
      (∑' n, |term n|) ≤ M * Real.exp (-c*d^2) / (1 - g * Real.exp (-2*c*d*h)) := by
  dsimp only
  have decay (n : ℕ) : Real.exp (-c * (d + n*h)^2) ≤
      Real.exp (-c*d^2) * Real.exp (-2*c*d*h)^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hc (sq_nonneg ((n : ℝ)*h))]
  have major (n : ℕ) : |sample n * weight a c (d+n*h)| ≤
      (M * Real.exp (-c*d^2)) * (g * Real.exp (-2*c*d*h))^n := by
    rw [abs_mul, mul_pow]
    calc
      _ ≤ (M * g^n) * (Real.exp (-c*d^2) * Real.exp (-2*c*d*h)^n) :=
        mul_le_mul (growth n) ((abs_weight_le ..).trans (decay n))
          (abs_nonneg _) (mul_nonneg hM (pow_nonneg hg _))
      _ = _ := by ring
  have geom := (hasSum_geometric_of_lt_one
    (mul_nonneg hg (Real.exp_pos _).le) ratio).mul_left (M * Real.exp (-c*d^2))
  have hs := Summable.of_nonneg_of_le (fun n => abs_nonneg _) major geom.summable
  exact ⟨hs, by simpa [div_eq_mul_inv] using (Summable.tsum_le_tsum major hs geom.summable).trans_eq geom.tsum_eq⟩

/-- Finite sample and kernel enclosures propagate through the same dot product
used at every endpoint. The two error contributions are asymmetric so that no
extra sample/kernel cross term is needed. -/
theorem dot_error {ι : Type*} (s : Finset ι) (sample mid kernel coeff rad err : ι → ℝ)
    (hs : ∀ i ∈ s, |sample i - mid i| ≤ rad i)
    (hk : ∀ i ∈ s, |kernel i - coeff i| ≤ err i) :
    |(∑ i ∈ s, sample i * kernel i) - ∑ i ∈ s, mid i * coeff i| ≤
      ∑ i ∈ s, (rad i * |kernel i| + |mid i| * err i) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  calc
    |sample i * kernel i - mid i * coeff i| =
        |(sample i - mid i) * kernel i + mid i * (kernel i - coeff i)| := by ring_nf
    _ ≤ |(sample i - mid i) * kernel i| + |mid i * (kernel i - coeff i)| := abs_add_le ..
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hs i hi) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hk i hi) (abs_nonneg _))

end Buthe.StageTwo.PlattGrid
