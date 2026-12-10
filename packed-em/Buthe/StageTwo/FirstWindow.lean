import Buthe.StageTwo.FirstZero
import Buthe.StageTwo.ZetaWindow

namespace Buthe.StageTwo.FirstWindow

/-- Exact Q80 coordinates of the zero witnessed by `FirstZero`. -/
def bracket : Bracket := ⟨EMLeaf.firstLeft, EMLeaf.firstRight⟩

theorem hasZero : ZetaWindow.HasZero bracket :=
  FirstZero.exists_zero_in_bracket

/-- The table to use for the explicit sum after the window count is proved. -/
def boxes : List ZeroBox := [ZetaWindow.simpleBox bracket]

/-- The first Q80 witness closes the window once the count with multiplicity
    for the whole strip is at most one. -/
theorem certified_of_count (upper : ZetaWindow.count 0 15 ≤ 1) :
    ZetaWindow.Certified 0 15 boxes := by
  have geometry : checkBrackets 0 (15 * 2^80) [bracket] = true := by decide +kernel
  have right : (ZetaWindow.q80 (15 * 2^80) : ℝ) ≤ 15 := by
    norm_num [ZetaWindow.q80]
  apply ZetaWindow.certified (by norm_num) (by norm_num [ZetaWindow.q80]) right geometry
  · intro b hb
    rw [List.mem_singleton.mp hb]
    exact hasZero
  · exact upper

end Buthe.StageTwo.FirstWindow
