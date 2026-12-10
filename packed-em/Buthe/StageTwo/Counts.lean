import Buthe.StageTwo.Brackets

namespace Buthe.StageTwo

/-- A zero with ordinate equal to the left endpoint is already in the prefix.
    The right endpoint is included. Each list entry is one occurrence. -/
def inWindow (leftClosed rightClosed : α → Bool) (zeros : List α) : List α :=
  zeros.filter fun z => !(leftClosed z) && rightClosed z

/-- Subtract closed prefix counts without removing or duplicating a shared
    boundary. Nesting must hold for every counted occurrence. -/
theorem prefix_add_window (leftClosed rightClosed : α → Bool) (zeros : List α)
    (nested : ∀ z ∈ zeros, leftClosed z = true → rightClosed z = true) :
    (zeros.filter leftClosed).length + (inWindow leftClosed rightClosed zeros).length =
      (zeros.filter rightClosed).length := by
  induction zeros with
  | nil => rfl
  | cons z zs ih =>
    have tail := ih (fun w hw => nested w (.tail _ hw))
    have here := nested z (.head _)
    cases l : leftClosed z with
    | false =>
      have noL : ¬leftClosed z = true := fun h => Bool.noConfusion (l.symm.trans h)
      rw [List.filter_cons_of_neg noL]
      cases r : rightClosed z with
      | false =>
        have noR : ¬rightClosed z = true := fun h => Bool.noConfusion (r.symm.trans h)
        have noW : ¬(!(leftClosed z) && rightClosed z) = true := by rw [l, r]; decide
        rw [List.filter_cons_of_neg noR]
        unfold inWindow at *
        rw [List.filter_cons_of_neg (p := fun w => !(leftClosed w) && rightClosed w) noW]
        exact tail
      | true =>
        have yesW : (!(leftClosed z) && rightClosed z) = true := by rw [l, r]; rfl
        rw [List.filter_cons_of_pos r]
        unfold inWindow at *
        rw [List.filter_cons_of_pos (p := fun w => !(leftClosed w) && rightClosed w) yesW]
        exact congrArg Nat.succ tail
    | true =>
      have r := here l
      have noW : ¬(!(leftClosed z) && rightClosed z) = true := by rw [l]; intro h; cases h
      rw [List.filter_cons_of_pos l, List.filter_cons_of_pos r]
      unfold inWindow at *
      rw [List.filter_cons_of_neg (p := fun w => !(leftClosed w) && rightClosed w) noW]
      change _ + 1 + _ = _ + 1
      rw [Nat.succ_add]
      exact congrArg Nat.succ tail

private theorem cancelPrefix (p n m : Nat) (h : p + n ≤ p + m) : n ≤ m := by
  rw [Nat.add_comm p n, Nat.add_comm p m] at h
  induction p with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

/-- A Turing proof can give a cumulative lower bound at the left and an
    upper bound at the right. Their difference bounds the assigned window. -/
theorem window_upper_of_prefix_bounds (leftClosed rightClosed : α → Bool)
    (zeros : List α) (leftLower budget : Nat)
    (nested : ∀ z ∈ zeros, leftClosed z = true → rightClosed z = true)
    (lower : leftLower ≤ (zeros.filter leftClosed).length)
    (upper : (zeros.filter rightClosed).length ≤ leftLower + budget) :
    (inWindow leftClosed rightClosed zeros).length ≤ budget := by
  have combined := Nat.le_trans (Nat.add_le_add_right lower (inWindow leftClosed rightClosed zeros).length)
    ((prefix_add_window leftClosed rightClosed zeros nested).symm ▸ upper)
  exact cancelPrefix _ _ _ combined

end Buthe.StageTwo
