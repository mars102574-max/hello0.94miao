import Buthe.StageTwo.GramCount

namespace Buthe.StageTwo.ZetaWindow

open Complex Set

/-- The left endpoint of a half-open window is excluded. Even if it is the
    ordinate of a zero, the analytic open-prefix count there is a valid lower bound. -/
theorem open_prefix_le_count (h : ℝ) : riemannZeta.N h ≤ (count 0 h : ℝ) := by
  classical
  rw [riemannZeta.N_eq_sum, count_eq_sum, Nat.cast_sum]
  trans ∑ z ∈ (Kadiri.zeroes_rect_univ_positive_height_finite h).toFinset,
    ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ)
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro z hz
    have member := Set.mem_toFinset.mp hz
    have strip := Kadiri.positiveHeightZero_re_mem_Ioo ⟨z, member⟩
    have hp : z ≠ 1 := by
      rintro rfl
      exact (lt_irrefl (1:ℝ)) (by simpa using strip.2)
    rw [riemannZeta.order, (analyticOn_riemannZeta z (by simpa using hp)).meromorphicOrderAt_eq]
    unfold analyticOrderNatAt
    cases analyticOrderAt riemannZeta z <;> rfl
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have member := Set.mem_toFinset.mp hz
      have strip := Kadiri.positiveHeightZero_re_mem_Ioo ⟨z, member⟩
      have inside : IsZero 0 h z := ⟨strip.1, strip.2, member.2.1.1, member.2.1.2.le, member.2.2⟩
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using inside
    · intros; positivity

/-- A certified lower analytic prefix and an upper right-closed prefix bound
    are sufficient for an independent window. No preceding leaf is imported. -/
theorem window_bound {l r : ℝ} {n m : ℕ} (hl : 0 ≤ l) (hr : l ≤ r)
    (left : (n:ℝ) ≤ riemannZeta.N l) (right : count 0 r ≤ n + m) :
    count l r ≤ m := by
  apply count_le_of_prefix_bounds hl hr _ right
  exact_mod_cast left.trans (open_prefix_le_count l)

end Buthe.StageTwo.ZetaWindow
