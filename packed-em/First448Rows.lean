import PackedTable.W000001.P0000
import Hello094Rows.W000001.P00000000G00
import Hello094Rows.W000001.P00000000G01
import Hello094Rows.W000001.P00000000G02
import Hello094Rows.W000001.P00000000G03
import Hello094Rows.W000001.P00000000G04
import Hello094Rows.W000001.P00000000G05
import Hello094Rows.W000001.P00000000G06
import Hello094Rows.W000001.P00000000G07
import Hello094Rows.W000001.P00000000G08
import Hello094Rows.W000001.P00000000G09
import Hello094Rows.W000001.P00000000G10
import Hello094Rows.W000001.P00000000G11
import Hello094Rows.W000001.P00000000G12
import Hello094Rows.W000001.P00000000G13

namespace First448Rows
open Buthe.StageTwo Buthe.StageTwo.ZetaWindow
open Hello094Rows.W000001
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def firstGroups := Hello094Data.W000001.P00000000.G0.boxes ++
    Hello094Data.W000001.P00000000.G1.boxes ++
    Hello094Data.W000001.P00000000.G2.boxes ++
    Hello094Data.W000001.P00000000.G3.boxes ++
    Hello094Data.W000001.P00000000.G4.boxes ++
    Hello094Data.W000001.P00000000.G5.boxes ++
    Hello094Data.W000001.P00000000.G6.boxes ++
    Hello094Data.W000001.P00000000.G7.boxes ++
    Hello094Data.W000001.P00000000.G8.boxes ++
    Hello094Data.W000001.P00000000.G9.boxes ++
    Hello094Data.W000001.P00000000.G10.boxes ++
    Hello094Data.W000001.P00000000.G11.boxes ++
    Hello094Data.W000001.P00000000.G12.boxes ++
    Hello094Data.W000001.P00000000.G13.boxes

private theorem first_found : ∀ b ∈ firstGroups, HasZero b := by
  have h := P00000000G00.witness
  have h := WindowTuring.row_append h P00000000G01.witness
  have h := WindowTuring.row_append h P00000000G02.witness
  have h := WindowTuring.row_append h P00000000G03.witness
  have h := WindowTuring.row_append h P00000000G04.witness
  have h := WindowTuring.row_append h P00000000G05.witness
  have h := WindowTuring.row_append h P00000000G06.witness
  have h := WindowTuring.row_append h P00000000G07.witness
  have h := WindowTuring.row_append h P00000000G08.witness
  have h := WindowTuring.row_append h P00000000G09.witness
  have h := WindowTuring.row_append h P00000000G10.witness
  have h := WindowTuring.row_append h P00000000G11.witness
  have h := WindowTuring.row_append h P00000000G12.witness
  exact WindowTuring.row_append h P00000000G13.witness


def boxes := PackedTable.W000001.P0000.boxes.take 448

theorem size : boxes.length = 448 := by decide +kernel

theorem found : ∀ b ∈ boxes, HasZero b := by
  rw [show boxes = firstGroups by decide +kernel]
  exact first_found

#print axioms found
end First448Rows
