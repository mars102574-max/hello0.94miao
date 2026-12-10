import First792Rows
import Prefix1175Count

namespace Prefix1175
open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- All strip zeros up to height 1175, at the first 792 issued Q80 rows. -/
theorem certified : Certified 0 1175 (First792Rows.boxes.map simpleBox) := by
  have scan : checkBrackets 0 (1175*2^80) First792Rows.boxes = true := by decide +kernel
  apply ZetaWindow.certified (by norm_num) (by norm_num [q80])
    (by norm_num [q80] : (q80 (1175*2^80) : ℝ) ≤ 1175) scan First792Rows.found
  rw [First792Rows.size]
  exact count_upper

def stageThree : SliceZeroEvidence 1175 1175 :=
  certified.forSlice (Nat.le_refl _) (certified.critical_line_on (by norm_num) (by norm_num))

#check stageThree.valid
#check certified.covers
#print axioms certified
#print axioms stageThree

end Prefix1175
