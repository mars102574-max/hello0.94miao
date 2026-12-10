import Buthe.StageTwo.WindowCertificate

namespace Buthe.StageTwo.WindowCertificate

/-- Return the actual final upper endpoint, so the next block starts its
    checks from exactly this point. An empty block preserves the cursor. -/
def scanBrackets (left right : Nat) : List Bracket → Option Nat
  | [] => some left
  | b :: rest =>
    if left < b.lo ∧ b.lo < b.hi ∧ b.hi ≤ b.lo + 2^16 ∧ b.hi < right then
      scanBrackets b.hi right rest
    else none

theorem scan_append {left middle right stop : Nat} {xs ys : List Bracket}
    (first : scanBrackets left right xs = some middle)
    (second : scanBrackets middle right ys = some stop) :
    scanBrackets left right (xs ++ ys) = some stop := by
  induction xs generalizing left with
  | nil =>
    have eq := Option.some.inj first
    exact eq.symm ▸ second
  | cons b bs ih =>
    change (if _ then scanBrackets b.hi right bs else none) = some middle at first
    change (if _ then scanBrackets b.hi right (bs ++ ys) else none) = some stop
    split at first
    · next h => rw [ite_eq_left h]; exact ih first
    · cases first

theorem scan_geometry {left right stop : Nat} {boxes : List Bracket}
    (ok : scanBrackets left right boxes = some stop) : checkBrackets left right boxes = true := by
  induction boxes generalizing left with
  | nil => rfl
  | cons b bs ih =>
    change (if _ then scanBrackets b.hi right bs else none) = some stop at ok
    change (decide _ && checkBrackets b.hi right bs) = true
    split at ok
    · next h => rw [decide_eq_true h, ih ok]; rfl
    · cases ok

theorem input_from_scan (w : Window) (boxes : List Bracket) {stop : Nat}
    (wok : w.formatOK = true)
    (data : scanBrackets w.left.hi w.right.lo boxes = some stop) :
    inspect w (some ⟨w,boxes⟩) = .awaitingAnalyticEvidence := by
  change (if (w.formatOK && decide (w = w) && checkBrackets w.left.hi w.right.lo boxes) = true
    then InputStatus.awaitingAnalyticEvidence else .invalid) = .awaitingAnalyticEvidence
  rw [wok,decide_eq_true (Eq.refl w),scan_geometry data]
  rfl

end Buthe.StageTwo.WindowCertificate
