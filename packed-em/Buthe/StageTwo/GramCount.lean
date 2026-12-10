import Buthe.StageTwo.GramBoundary
import Zeta.Gram.ZeroCounting

namespace Buthe.StageTwo

open Complex Set

theorem WindowCertificate.Boundary.gramRoot_at_gramPoint {b : WindowCertificate.Boundary}
    {n : ℕ} (encloses : b.encloses (gramPoint n)) : b.gramRoot n (gramPoint n) := by
  exact ⟨encloses, gramPoint_seven_le n,
    (WindowCertificate.theta_eq_continuous_argument (gramPoint_pos _).le).trans (gramPoint_theta_eq n)⟩

theorem WindowCertificate.Boundary.hasExactHeight_of_gramPoint {b : WindowCertificate.Boundary}
    {n : ℕ} (key : b.key = .gram n) (encloses : b.encloses (gramPoint n)) :
    b.HasExactHeight := by
  rw [Boundary.HasExactHeight, key]
  refine ⟨gramPoint n, gramRoot_at_gramPoint encloses, fun u hu => ?_⟩
  have hu7 := hu.2.1
  have hθ := (WindowCertificate.theta_eq_continuous_argument
    ((show (0 : ℝ) ≤ 7 by norm_num).trans hu7)).symm.trans hu.2.2
  exact (existsUnique_gramPoint n).unique ⟨hu7, hθ⟩ ⟨gramPoint_seven_le _, gramPoint_theta_eq _⟩

theorem WindowCertificate.Boundary.height_eq_gramPoint {b : WindowCertificate.Boundary}
    {n : ℕ} (key : b.key = .gram n) (exactHeight : b.HasExactHeight) :
    b.height = gramPoint n := by
  have unique : ∃! t, b.gramRoot n t := by simpa only [Boundary.HasExactHeight, key] using exactHeight
  have existsRoot := unique.exists
  simp only [Boundary.height, key, dite_eq_left existsRoot]
  have prop := Classical.choose_spec existsRoot
  have hθ := (WindowCertificate.theta_eq_continuous_argument
    ((show (0 : ℝ) ≤ 7 by norm_num).trans prop.2.1)).symm.trans prop.2.2
  exact (existsUnique_gramPoint n).unique ⟨prop.2.1, hθ⟩
    ⟨gramPoint_seven_le _, gramPoint_theta_eq _⟩

namespace ZetaWindow

theorem count_prefix_le_N {h T : ℝ} (ht : h < T) :
    (count 0 h : ℝ) ≤ riemannZeta.N T := by
  rw [count_eq_sum, Nat.cast_sum, riemannZeta.N_eq_sum]
  have hpole {z : ℂ} (hz : IsZero 0 h z) : z ≠ 1 := by
    rintro rfl
    exact (lt_irrefl (1 : ℝ)) (by simpa using hz.2.1)
  have horder {z : ℂ} (hz : IsZero 0 h z) :
      ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ) = (riemannZeta.order z : ℝ) := by
    have ha := analyticOn_riemannZeta z (by simpa using hpole hz)
    rw [riemannZeta.order, ha.meromorphicOrderAt_eq]
    unfold analyticOrderNatAt
    cases analyticOrderAt riemannZeta z <;> rfl
  have hsubset : ∀ z, IsZero 0 h z → z ∈ riemannZeta.zeroes_rect univ (Ioo 0 T) := by
    intro z hz
    exact ⟨mem_univ z.re, ⟨hz.2.2.1, hz.2.2.2.1.trans_lt ht⟩, hz.2.2.2.2⟩
  refine (le_of_eq (Finset.sum_congr rfl (fun z hz => ?_))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z hz _ => ?_))
  · exact horder (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hz)
  · exact Set.mem_toFinset.mpr (hsubset z
      (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hz))
  · have h := Kadiri.riemannZeta_one_le_order_positiveHeightZero ⟨z, Set.mem_toFinset.mp hz⟩
    exact_mod_cast ((by decide : (0 : ℤ) ≤ 1).trans h)

theorem count_prefix_add_witnesses_le_N {h T : ℝ} (ht : h < T) (ts : List ℝ)
    (ordered : ts.Pairwise (· < ·))
    (witnesses : ∀ t ∈ ts, 0 < t ∧ h < t ∧ t < T ∧ riemannZeta (1 / 2 + I * t) = 0) :
    (count 0 h : ℝ) + ts.length ≤ riemannZeta.N T := by
  induction ts using List.reverseRecOn generalizing T with
  | nil => simpa using count_prefix_le_N ht
  | append_singleton ts t ih =>
    obtain ⟨htpos, hht, htt, hz⟩ := witnesses t (by simp)
    have hpair := List.pairwise_append.mp ordered
    have ih' := ih hht hpair.1 (fun u hu => by
      obtain ⟨hu0, hhu, _, hzu⟩ := witnesses u (List.mem_append_left _ hu)
      exact ⟨hu0, hhu, hpair.2.2 u hu t (by simp), hzu⟩)
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith [riemannZeta.N_add_one_le_of_zero htpos hz htt]

/-- Disjoint rational witness intervals above the closed cutoff may be
    subtracted from a rigorously known open prefix count. -/
theorem count_prefix_add_intervals_le_N {h T : ℝ} (ht : h < T)
    (ranges : List (ℚ × ℚ)) (ordered : ranges.Pairwise (fun a b => a.2 ≤ b.1))
    (witnesses : ∀ b ∈ ranges, 0 ≤ (b.1 : ℝ) ∧ h ≤ (b.1 : ℝ) ∧ (b.2 : ℝ) ≤ T ∧
      ∃ t ∈ Ioo (b.1 : ℝ) (b.2 : ℝ), riemannZeta (1 / 2 + I * t) = 0) :
    (count 0 h : ℝ) + ranges.length ≤ riemannZeta.N T := by
  induction ranges using List.reverseRecOn generalizing T with
  | nil => simpa using count_prefix_le_N ht
  | append_singleton rs b ih =>
    obtain ⟨bpos, bh, _, t, tb, hz⟩ := witnesses b (by simp)
    have parts := List.pairwise_append.mp ordered
    have ih' := ih (bh.trans_lt tb.1) parts.1 (fun a ha => by
      obtain ⟨ha0, hah, _, hw⟩ := witnesses a (List.mem_append_left _ ha)
      have hab : (a.2 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast parts.2.2 a ha b (by simp)
      exact ⟨ha0, hah, (hab.trans_lt tb.1).le, hw⟩)
    have tT := tb.2.trans_le (witnesses b (by simp)).2.2.1
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith [riemannZeta.N_add_one_le_of_zero (bpos.trans_lt tb.1) hz tT]

end ZetaWindow
end Buthe.StageTwo
