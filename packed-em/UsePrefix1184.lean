import Prefix1184
import Prefix1175
import Buthe.AnalyticCertificate
namespace StageThree1184
open Buthe
def zeros : SliceZeroEvidence 1184 1184 := Prefix1184.stageThree
theorem valid : ValidZeroList 0 1184 zeros.boxes := zeros.valid
theorem number_of_boxes : zeros.boxes.length = 800 := by
  change (First800Rows.boxes.map StageTwo.ZetaWindow.simpleBox).length = 800
  simpa only [List.length_map] using First800Rows.size
noncomputable def finiteTerm (c eps : ℚ) (x : ℝ) : ℝ :=
  finiteZeroTerm ⟨c, eps, 1184, 1184⟩ zeros x

/-- The explicit sum can stop at the preceding certificate; the new proof
    supplies the critical-line statement on the additional nine height units. -/
def zerosWithTail : SliceZeroEvidence 1175 1184 :=
  Prefix1175.certified.forSlice (by decide)
    (Prefix1184.certified.critical_line_on (by norm_num) (by norm_num))

noncomputable def finiteTermWithTail (c eps : ℚ) (x : ℝ) : ℝ :=
  finiteZeroTerm ⟨c, eps, 1175, 1184⟩ zerosWithTail x
#print axioms valid
#print axioms number_of_boxes
#print axioms finiteTerm
#print axioms finiteTermWithTail
end StageThree1184
