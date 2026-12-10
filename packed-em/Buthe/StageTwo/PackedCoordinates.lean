import Buthe.StageTwo.BracketChunks

/-! A page of Q80 brackets stored as positive increments from the preceding
upper endpoint. The low 16 bits of each digit store the width minus one.
The remaining bits store the gap minus one. -/

namespace Buthe.StageTwo.PackedCoordinates

open WindowCertificate

structure Page where
  count : Nat
  word : Nat

private def gap (digit : Nat) := digit / 65536 + 1
private def width (digit : Nat) := digit % 65536 + 1

/-- Distance advanced by a page, in units of the Q80 grid. -/
def span (bits : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, word =>
    let digit := word % 2^bits
    (gap digit + width digit) + span bits n (word >>> bits)

def decode (bits : Nat) : Nat → Nat → Nat → List Bracket
  | 0, _, _ => []
  | n+1, word, previous =>
    let digit := word % 2^bits
    let lo := previous + gap digit
    let hi := lo + width digit
    ⟨lo, hi⟩ :: decode bits n (word >>> bits) hi

theorem decode_length (bits n word previous : Nat) :
    (decode bits n word previous).length = n := by
  induction n generalizing word previous with
  | zero => rfl
  | succ n ih => simp only [decode, List.length_cons, ih]

theorem scan_decode (bits n word previous right : Nat)
    (inside : previous + span bits n word < right) :
    scanBrackets previous right (decode bits n word previous) =
      some (previous + span bits n word) := by
  induction n generalizing word previous with
  | zero => rfl
  | succ n ih =>
    let d := word % 2^bits
    have gapPos : 0 < gap d := Nat.zero_lt_succ _
    have widthPos : 0 < width d := Nat.zero_lt_succ _
    have narrow : width d ≤ 2^16 := Nat.mod_lt _ (by decide : 0 < 65536)
    change previous + ((gap d + width d) + span bits n (word >>> bits)) < right at inside
    have ok : previous < previous + gap d ∧
        previous + gap d < previous + gap d + width d ∧
        previous + gap d + width d ≤ previous + gap d + 2^16 ∧
        previous + gap d + width d < right := by omega
    change (if _ then scanBrackets (previous + gap d + width d) right
      (decode bits n (word >>> bits) (previous + gap d + width d)) else none) =
        some (previous + ((gap d + width d) + span bits n (word >>> bits)))
    rw [ite_eq_left ok]
    simpa only [Nat.add_assoc] using
      (ih (word >>> bits) (previous + gap d + width d) (by omega))

def pageRows (bits start : Nat) : List Page → List Bracket
  | [] => []
  | p :: ps =>
    decode bits p.count p.word start ++
      pageRows bits (start + span bits p.count p.word) ps

def pagesSpan (bits : Nat) (ps : List Page) : Nat :=
  (ps.map fun p => span bits p.count p.word).sum

theorem pages_size (bits start : Nat) (ps : List Page) :
    (pageRows bits start ps).length = (ps.map Page.count).sum := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih => simp only [pageRows, List.length_append, decode_length, ih,
      List.map_cons, List.sum_cons]

/-- The only numeric work for a batch is to sum its packed increments. -/
theorem pages_scan {bits start stop right : Nat} {ps : List Page}
    (ends : start + pagesSpan bits ps = stop) (inside : stop < right) :
    scanBrackets start right (pageRows bits start ps) = some stop := by
  induction ps generalizing start with
  | nil => simpa [pageRows, pagesSpan, scanBrackets] using congrArg some ends
  | cons p ps ih =>
    change start + (span bits p.count p.word + pagesSpan bits ps) = stop at ends
    exact scan_append (scan_decode _ _ _ _ _ (by omega)) (ih (by omega))

end Buthe.StageTwo.PackedCoordinates
