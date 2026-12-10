import First448Rows
import Hello094Rows.W000001.P00000000G14
import Hello094Rows.W000001.P00000000G15
import Hello094Rows.W000001.P00000000G16
import Hello094Rows.W000001.P00000000G17
import Hello094Rows.W000001.P00000000G18
import Hello094Rows.W000001.P00000000G19
import Hello094Rows.W000001.P00000000G20
import Hello094Rows.W000001.P00000000G21
import Hello094Rows.W000001.P00000000G22
import Hello094Rows.W000001.P00000000G23
namespace First768Rows
open Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def boxes := PackedTable.W000001.P0000.boxes.take 768
theorem size : boxes.length = 768 := by decide +kernel
theorem found : ∀ b ∈ boxes, HasZero b := by
  have h := First448Rows.found
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G14.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G15.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G16.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G17.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G18.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G19.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G20.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G21.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G22.witness
  have h := WindowTuring.row_append h Hello094Rows.W000001.P00000000G23.witness
  rw [show boxes = ((((((((((First448Rows.boxes ++ Hello094Data.W000001.P00000000.G14.boxes) ++ Hello094Data.W000001.P00000000.G15.boxes) ++ Hello094Data.W000001.P00000000.G16.boxes) ++ Hello094Data.W000001.P00000000.G17.boxes) ++ Hello094Data.W000001.P00000000.G18.boxes) ++ Hello094Data.W000001.P00000000.G19.boxes) ++ Hello094Data.W000001.P00000000.G20.boxes) ++ Hello094Data.W000001.P00000000.G21.boxes) ++ Hello094Data.W000001.P00000000.G22.boxes) ++ Hello094Data.W000001.P00000000.G23.boxes) by decide +kernel]
  exact h
#print axioms found
end First768Rows
