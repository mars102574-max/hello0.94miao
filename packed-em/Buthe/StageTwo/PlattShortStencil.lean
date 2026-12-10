import Buthe.StageTwo.PlattSampleBound

namespace Buthe.StageTwo.PlattGrid.ShortStencil

/-- Exact binary64 width selected by the two-window numerical stencil scan. -/
noncomputable abbrev width : ℝ := 8106479329266893 / 18014398509481984
noncomputable abbrev decay : ℝ := 1 / (2 * width^2)

private theorem exp_half_floor : (16487 / 10000 : ℝ) ≤ Real.exp (1/2) := by
  apply (sq_le_sq₀ (by norm_num) (Real.exp_pos _).le).mp
  rw [sq (Real.exp _), ← Real.exp_add, show (1/2:ℝ)+1/2=1 by norm_num]
  linarith only [Real.exp_one_gt_d9]

private theorem one_tail (a d start step : ℝ)
    (hd : 99/16 ≤ d) (hs : |start| ≤ 2192300) (hh : |step| ≤ 1/16) :
    let term := fun n : ℕ => scaledLambda (start+n*step) * weight a decay (d+n*(1/16))
    Summable (fun n => |term n|) ∧ (∑' n, |term n|) ≤ 1/2^111 := by
  dsimp only
  have c : (2469/1000 : ℝ) ≤ decay := by norm_num [decay,width]
  have growth (n : ℕ) : |scaledLambda (start+n*step)| ≤ 35100000 * (101/100:ℝ)^n := by
    have powers : 1+(n:ℝ)/100 ≤ (101/100:ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith only [mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 101/100),
          (Nat.cast_nonneg (α:=ℝ) n)]
    have loc : |start+n*step| ≤ 2192300+(n:ℝ)*(1/16) := by
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
      exact add_le_add hs (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n))
    linarith only [scaledLambda_affine (start+n*step), loc, Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_left powers (by norm_num : (0:ℝ) ≤ 35100000)]
  have drift : 19/10 ≤ 2*decay*d*(1/16) := calc
    (19/10:ℝ) ≤ 2*(2469/1000)*(99/16)*(1/16) := by norm_num
    _ ≤ _ := by gcongr
  have peak : 189/2 ≤ decay*d^2 := calc
    (189/2:ℝ) ≤ (2469/1000)*(99/16)^2 := by norm_num
    _ ≤ _ := by gcongr
  have ratio : (101/100) * Real.exp (-2*decay*d*(1/16)) ≤ 1/6 := by
    rw [show -2*decay*d*(1/16) = -(2*decay*d*(1/16)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have e : (606/100:ℝ) ≤ Real.exp (19/10) := by
      rw [show (19/10:ℝ) = 3*(1/2)+2/5 by norm_num,Real.exp_add,
        show (3:ℝ)*(1/2) = (3:ℕ)*(1/2:ℝ) by norm_num, Real.exp_nat_mul]
      calc
        _ ≤ (16487/10000:ℝ)^3*(1+2/5) := by norm_num
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_half_floor 3)
          (by linarith [Real.add_one_le_exp (2/5)]) (by norm_num) (by positivity)
    linarith only [e,Real.exp_le_exp.mpr drift]
  have small : Real.exp (-decay*d^2) ≤ 1/(16487/10000:ℝ)^189 := by
    rw [show -decay*d^2 = -(decay*d^2) by ring,Real.exp_neg,one_div]
    apply inv_anti₀ (by positivity)
    calc
      (16487/10000:ℝ)^189 ≤ (Real.exp (1/2))^189 := by gcongr; exact exp_half_floor
      _ = Real.exp (189/2) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr peak
  have b := omittedTail a decay d (1/16) 35100000 (101/100) (by norm_num [decay,width] : 0 ≤ decay) (by norm_num)
    (by norm_num) (by linarith : (101/100) * Real.exp (-2*decay*d*(1/16)) < 1) _ growth
  refine ⟨b.1,b.2.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  calc
    _ ≤ 35100000 * (1/(16487/10000:ℝ)^189) * 2^111 := by gcongr
    _ ≤ 5/6 := by norm_num
    _ ≤ _ := by linarith only [ratio]

noncomputable def gridTerm (t : ℝ) (j : ℤ) : ℝ :=
  scaledLambda (j/16) * weight (Real.pi*16)
    decay (j/16-t)

/-- Keeping indices k-98 through k+99 leaves two absolutely convergent
tails with combined mass at most 2⁻¹¹⁰, uniformly throughout the first two windows. -/
theorem stencil_tails (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2192283) :
    let k := ⌊16*t⌋
    let l := fun n : ℕ => |gridTerm t (k-99-n)|
    let r := fun n : ℕ => |gridTerm t (k+100+n)|
    Summable l ∧ Summable r ∧ (∑' n, l n) + (∑' n, r n) ≤ 1/2^110 := by
  let k := ⌊16*t⌋
  have low : (k:ℝ) ≤ 16*t := Int.floor_le _
  have high : 16*t < (k:ℝ)+1 := Int.lt_floor_add_one _
  let L : ℝ := (k-99 : ℤ)/16
  let R : ℝ := (k+100 : ℤ)/16
  have hL : L = ((k:ℝ)-99)/16 := by simp [L]
  have hR : R = ((k:ℝ)+100)/16 := by simp [R]
  let c : ℝ := decay
  have lhs := one_tail (Real.pi*16) (t-L) L (-(1/16))
    (by linarith) ((abs_le).mpr ⟨by linarith, by linarith⟩) (by norm_num)
  have rhs := one_tail (Real.pi*16) (R-t) R (1/16)
    (by linarith) ((abs_le).mpr ⟨by linarith, by linarith⟩) (by norm_num)
  have even (u : ℝ) : weight (Real.pi*16) c (-u) = weight (Real.pi*16) c u := by
    simp [weight]
  have leftTerm (n : ℕ) :
      gridTerm t (k-99-n) = scaledLambda (L+n*(-(1/16))) *
        weight (Real.pi*16) c ((t-L)+n*(1/16)) := by
    have posn : ((k-99-(n:ℤ):ℤ):ℝ)/16 = L+n*(-(1/16)) := by
      rw [hL]; push_cast; ring
    rw [gridTerm, posn, show L+n*(-(1/16))-t = -((t-L)+n*(1/16)) by ring]
    exact congrArg (scaledLambda _ * ·) (even _)
  have rightTerm (n : ℕ) :
      gridTerm t (k+100+n) = scaledLambda (R+n*(1/16)) *
        weight (Real.pi*16) c ((R-t)+n*(1/16)) := by
    have posn : ((k+100+(n:ℤ):ℤ):ℝ)/16 = R+n*(1/16) := by
      rw [hR]; push_cast; ring
    rw [gridTerm, posn, show R+n*(1/16)-t = (R-t)+n*(1/16) by ring]
  change Summable (fun n : ℕ => |gridTerm t (k-99-n)|) ∧
    Summable (fun n : ℕ => |gridTerm t (k+100+n)|) ∧
    (∑' n : ℕ, |gridTerm t (k-99-n)|) + (∑' n : ℕ, |gridTerm t (k+100+n)|) ≤ _
  simp only [leftTerm, rightTerm]
  exact ⟨lhs.1, rhs.1, (add_le_add lhs.2 rhs.2).trans (by norm_num)⟩

#print axioms stencil_tails

/-- Error of replacing the infinite Gaussian–sinc sampling series by the
actual 198-term stencil. Aliasing of the infinite series is a separate term. -/
theorem stencil_truncation (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2192283) :
    |(∑' j : ℤ, gridTerm t j) -
        ∑ n ∈ Finset.range 198, gridTerm t (⌊16*t⌋-98+n)| ≤ 1/2^110 := by
  let k := ⌊16*t⌋
  let f : ℤ → ℝ := fun j => gridTerm t (k-98+j)
  have negIdx (n : ℕ) : f (-(n+1)) = gridTerm t (k-99-n) := by
    dsimp [f]; congr 1; omega
  have posIdx (n : ℕ) : f ((n+198:ℕ):ℤ) = gridTerm t (k+100+n) := by
    dsimp [f]; congr 1; omega
  obtain ⟨leftSum, rightSum, mass⟩ := stencil_tails t lo hi
  have leftNorm : Summable (fun n : ℕ => ‖f (-(n+1))‖) := by
    simpa only [Real.norm_eq_abs, negIdx] using leftSum
  have rightNorm : Summable (fun n : ℕ => ‖f ((n+198:ℕ):ℤ)‖) := by
    simpa only [Real.norm_eq_abs, posIdx] using rightSum
  have posSum : Summable (fun n : ℕ => f n) := (summable_nat_add_iff 198).mp rightNorm.of_norm
  have shift : (∑' j : ℤ, f j) = ∑' j : ℤ, gridTerm t j :=
    (Equiv.addLeft (k-98)).tsum_eq _
  rw [← shift, tsum_of_nat_of_neg_add_one posSum leftNorm.of_norm, ← posSum.sum_add_tsum_nat_add 198]
  change |((∑ n ∈ Finset.range 198, f n) + _) + _ - (∑ n ∈ Finset.range 198, f n)| ≤ _
  rw [add_assoc, add_sub_cancel_left]
  apply (abs_add_le ..).trans
  have estimate := add_le_add (norm_tsum_le_tsum_norm rightNorm) (norm_tsum_le_tsum_norm leftNorm)
  simp only [Real.norm_eq_abs, posIdx, negIdx] at estimate ⊢
  exact estimate.trans (by simpa only [add_comm] using mass)

#print axioms stencil_truncation

end Buthe.StageTwo.PlattGrid.ShortStencil
