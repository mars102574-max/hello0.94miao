import First792Rows
import PackedW000001R00000793

namespace First800Rows
open Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def boxes := PackedTable.W000001.P0000.boxes.take 800
theorem size : boxes.length = 800 := by decide +kernel
theorem found : ∀ b ∈ boxes, HasZero b := by
  rw [show boxes = First792Rows.boxes ++ PackedW000001R00000793.boxes by decide +kernel]
  exact WindowTuring.row_append First792Rows.found PackedW000001R00000793.found
#print axioms found
end First800Rows
