import Buthe.StageTwo.Brackets

namespace Buthe.StageTwo

/-- A nonnegative ordinate is enclosed at precision k in units of 2^(-80-k).
    Refinement nests the closed intervals after doubling their integer scale. -/
structure Ordinate where
  low : Nat → Nat
  high : Nat → Nat
  ordered : ∀ k, low k ≤ high k
  lowerRefines : ∀ k, 2 * low k ≤ low (k+1)
  upperRefines : ∀ k, high (k+1) ≤ 2 * high k
  tight : ∀ k, high k ≤ low k + 1

/-- Scaling a Q80 endpoint to the precision of the k-th enclosure. -/
def atDepth (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => 2 * atDepth v k

def Ordinate.inside (box : Bracket) (t : Ordinate) : Prop :=
  ∃ k, atDepth box.lo k < t.low k ∧ t.high k < atDepth box.hi k

private theorem scale_order {a b : Nat} (lt : a < b) (k : Nat) :
    atDepth a k < atDepth b k := by
  induction k with
  | zero => exact lt
  | succ _ ih => exact Nat.mul_lt_mul_of_pos_left ih (by decide)

private theorem keepLower (t : Ordinate) (v : Nat) {k m : Nat}
    (km : k ≤ m) (h : atDepth v k < t.low k) : atDepth v m < t.low m := by
  induction km with
  | refl => exact h
  | step km ih =>
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide)) (t.lowerRefines _)

private theorem keepUpper (t : Ordinate) (v : Nat) {k m : Nat}
    (km : k ≤ m) (h : t.high k < atDepth v k) : t.high m < atDepth v m := by
  induction km with
  | refl => exact h
  | step km ih =>
    exact Nat.lt_of_le_of_lt (t.upperRefines _) (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- Membership witnesses at different precisions are compared at a common
    refinement; neither endpoint is rounded into the adjacent bracket. -/
theorem separate_ordinates (a b : Bracket) (sep : a.hi < b.lo) (t : Ordinate)
    (ha : Ordinate.inside a t) (hb : Ordinate.inside b t) : False := by
  obtain ⟨k, _, hk⟩ := ha
  obtain ⟨m, hm, _⟩ := hb
  let j := k+m
  have kj : k ≤ j := Nat.le_add_right k m
  have mj : m ≤ j := by unfold j; rw [Nat.add_comm]; exact Nat.le_add_right m k
  have h₁ := keepUpper t _ kj hk
  have h₂ := keepLower t _ mj hm
  exact Nat.not_le_of_gt (Nat.lt_trans h₁ (Nat.lt_trans (scale_order sep j) h₂)) (t.ordered j)

/-- Instantiate the geometry with concrete ordinates while keeping ζ-specific
    existence and total multiplicity as explicit proof obligations. -/
theorem isolate_ordinates {Point : Type u} (ordinate : Point → Ordinate) (onLine : Point → Prop)
    {boxes : List Bracket} {roots : List Point} {left right : Nat}
    (geometry : checkBrackets left right boxes = true)
    (witness : ∀ b ∈ boxes, ∃ z, z ∈ roots ∧ Ordinate.inside b (ordinate z) ∧ onLine z)
    (count : roots.length ≤ boxes.length) :
    Isolated (fun b z => Ordinate.inside b (ordinate z)) onLine boxes roots :=
  isolate_checked_brackets geometry (fun a b sep z => separate_ordinates a b sep (ordinate z))
    witness count

end Buthe.StageTwo
