import First800Rows
import Prefix1184Count

namespace Prefix1184
open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- All strip zeros up to height 1184, at the first 800 issued Q80 rows. -/
theorem certified : Certified 0 1184 (First800Rows.boxes.map simpleBox) := by
  have scan : checkBrackets 0 (1184*2^80) First800Rows.boxes = true := by decide +kernel
  apply ZetaWindow.certified (by norm_num) (by norm_num [q80])
    (by norm_num [q80] : (q80 (1184*2^80) : ℝ) ≤ 1184) scan First800Rows.found
  rw [First800Rows.size]
  exact count_upper

def stageThree : SliceZeroEvidence 1184 1184 :=
  certified.forSlice (Nat.le_refl _) (certified.critical_line_on (by norm_num) (by norm_num))

#check stageThree.valid
#check certified.covers
#print axioms certified
#print axioms stageThree

end Prefix1184
