import Buthe.StageTwo.DirichletInterpolation

namespace Buthe.StageTwo.SharedBand

open Complex Finset DirichletInterpolation

/-- Taking out the phase at the first frequency makes the Taylor remainder depend
    on the logarithmic width of a frequency block, not on its largest log. -/
private theorem term_at_offset (center delta : ℝ) (first n : ℕ) (hn : 0 < n) :
    (n : ℂ)^(-(1/2+I*(center+delta))) =
      exp (-I * (Real.log first : ℂ) * delta) *
        ((n : ℂ)^(-(1/2+I*center)) *
          exp ((-I * ((Real.log n - Real.log first : ℝ) : ℂ)) * delta)) := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have lg : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ n)]
  rw [Complex.cpow_def_of_ne_zero nz, Complex.cpow_def_of_ne_zero nz, lg]
  simp only [← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

noncomputable def coefficient (center : ℝ) (first stop k : ℕ) : ℂ :=
  ∑ n ∈ Ico first stop, (n : ℂ)^(-(1/2 + I*center)) *
      (-I * ((Real.log n - Real.log first : ℝ) : ℂ))^k

noncomputable def phase (first : ℕ) (delta : ℝ) : ℂ :=
  exp (-I * (Real.log first : ℂ) * delta)

theorem phase_norm (first : ℕ) (delta : ℝ) : ‖phase first delta‖ = 1 := by
  have arg : -I * (Real.log first : ℂ) * delta =
      ((-(Real.log first * delta) : ℝ) : ℂ) * I := by push_cast; ring
  rw [phase, arg, Complex.norm_exp_ofReal_mul_I]

/-- One coefficient vector certifies this finite Dirichlet sum at every offset
    whose product with the frequency spread is bounded by u. -/
theorem error (center delta u : ℝ) (first stop K : ℕ) (pos : 0 < first)
    (spread : ∀ n ∈ Ico first stop, |delta| * |Real.log n - Real.log first| ≤ u)
    (small : u < K + 1) :
    ‖(∑ n ∈ Ico first stop, (n : ℂ)^(-(1/2 + I*(center+delta)))) -
       phase first delta * (∑ k ∈ range K,
         coefficient center first stop k * (delta : ℂ)^k / k.factorial)‖
      ≤ (stop-first : ℕ) * radius u K := by
  let a (n : ℕ) : ℂ := (n : ℂ)^(-(1/2 + I*center))
  let b (n : ℕ) : ℂ := -I * ((Real.log n - Real.log first : ℝ) : ℂ)
  have actual :
      (∑ n ∈ Ico first stop, (n : ℂ)^(-(1/2 + I*(center+delta)))) =
        phase first delta * ∑ n ∈ Ico first stop, a n * exp (b n * delta) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n hn => term_at_offset center delta first n (pos.trans_le (mem_Ico.mp hn).1)
  have poly : (∑ k ∈ range K, coefficient center first stop k * (delta : ℂ)^k / k.factorial) =
      ∑ n ∈ Ico first stop, a n * ∑ k ∈ range K, (b n * delta)^k / k.factorial := by
    unfold coefficient
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mul_pow]
    dsimp [a,b]
    ring
  rw [actual, poly, ← mul_sub, norm_mul, phase_norm, one_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ico first stop, ‖a n * exp (b n * delta) -
            a n * ∑ k ∈ range K, (b n * delta)^k / k.factorial‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico first stop, radius u K := by
      apply sum_le_sum
      intro n hn
      have np : 0 < n := pos.trans_le (mem_Ico.mp hn).1
      have amp : ‖a n‖ ≤ 1 := by
        dsimp [a]
        rw [Complex.norm_natCast_cpow_of_pos np]
        apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast np)
        simp
      have z : ‖b n * (delta:ℂ)‖ ≤ u := by
        simpa only [b, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_comm] using spread n hn
      rw [← mul_sub, norm_mul]
      calc
        _ ≤ 1 * ‖exp (b n * delta) - ∑ k ∈ range K, (b n * delta)^k / k.factorial‖ :=
          mul_le_mul_of_nonneg_right amp (norm_nonneg _)
        _ ≤ radius u K := by
          rw [one_mul]
          exact DirichletInterpolation.exp_tail _ u K z small
    _ = _ := by simp

/-- With geometric frequency blocks the log estimate follows just from integer
    endpoints. The same bound can be used on either side of a band centre. -/
theorem unit_spread (first stop n : ℕ) (delta : ℝ) (hf : 0 < first)
    (hn : n ∈ Ico first stop) (size : 64 * (stop - 1 - first) ≤ first)
    (width : |delta| ≤ 64) : |delta| * |Real.log n - Real.log first| ≤ 1 := by
  have nf := (mem_Ico.mp hn).1
  have ns := (mem_Ico.mp hn).2
  have hratio : n/ (first : ℝ) ≤ 1 + 1/64 := by
    apply (div_le_iff₀ (by exact_mod_cast hf : (0:ℝ)<first)).2
    have h : 64 * n ≤ 65 * first := by omega
    have hr : (64:ℝ)*n ≤ 65*first := by exact_mod_cast h
    linarith
  have np : (0:ℝ) < n := by exact_mod_cast hf.trans_le nf
  have fp : (0:ℝ) < first := by exact_mod_cast hf
  have order := Real.log_le_log fp (show (first:ℝ) ≤ n by exact_mod_cast nf)
  rw [abs_of_nonneg (sub_nonneg.mpr order), ← Real.log_div np.ne' fp.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos np fp)
  calc
    _ ≤ 64 * (1/64:ℝ) := mul_le_mul width (by linarith) (Real.log_nonneg (by
      exact (one_le_div fp).mpr (by exact_mod_cast nf))) (by norm_num)
    _ = _ := by norm_num

end Buthe.StageTwo.SharedBand
