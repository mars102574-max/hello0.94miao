import First776Rows
import PlannedW000001R00000777
import PlannedW000001R00000785
namespace First792Rows
open Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def boxes := PackedTable.W000001.P0000.boxes.take 792
theorem size : boxes.length = 792 := by decide +kernel
theorem found : ∀ b ∈ boxes, HasZero b := by
  rw [show boxes = First776Rows.boxes ++ (PlannedW000001R00000777.boxes ++ PlannedW000001R00000785.boxes) by decide +kernel]
  exact WindowTuring.row_append First776Rows.found
    (WindowTuring.row_append PlannedW000001R00000777.found PlannedW000001R00000785.found)
#print axioms found
end First792Rows
