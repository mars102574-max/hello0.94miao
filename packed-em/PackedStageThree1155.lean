import PackedW000001R00000769
import First768Rows
import Prefix1155Count
import Buthe.AnalyticCertificate

namespace PackedStageThree1155
open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def boxes := PackedTable.W000001.P0000.boxes.take 776

theorem found : ∀ b ∈ boxes, HasZero b := by
  rw [show boxes = First768Rows.boxes ++ PackedW000001R00000769.boxes by decide +kernel]
  exact WindowTuring.row_append First768Rows.found PackedW000001R00000769.found

theorem certified : Certified 0 1155 (boxes.map simpleBox) := by
  apply ZetaWindow.certified (by norm_num) (by norm_num [q80])
    (by norm_num [q80] : (q80 (1155*2^80) : ℝ) ≤ 1155)
    (show checkBrackets 0 (1155*2^80) boxes = true by decide +kernel) found
  rw [show boxes.length = 776 by decide +kernel]
  exact Prefix1155.count_upper

def zeroInput : SliceZeroEvidence 1155 1155 :=
  certified.forSlice le_rfl (certified.critical_line_on (by norm_num) (by norm_num))

noncomputable def term (c epsilon : ℚ) (x : ℝ) : ℝ :=
  finiteZeroTerm ⟨c, epsilon, 1155, 1155⟩ zeroInput x

#print axioms certified
#print axioms zeroInput
end PackedStageThree1155
