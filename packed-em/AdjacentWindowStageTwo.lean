import PackedW000001R00000793
import AdjacentRows801
import AdjacentLower1175
import AdjacentUpper1184
import AdjacentLower1184
import AdjacentUpper1194

namespace AdjacentWindowStageTwo

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def firstBoxes := PackedW000001R00000793.boxes
def secondBoxes := AdjacentRows801.boxes

theorem first_size : firstBoxes.length = 8 := by decide +kernel
theorem second_size : secondBoxes.length = 9 := by decide +kernel

private theorem prefix_upper_1184 : count 0 1184 ≤ 800 := by
  exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1184 : ℝ) < 1184500/1000 by norm_num)).trans
    AdjacentUpper1184.bound

private theorem prefix_upper_1194 : count 0 1194 ≤ 809 := by
  exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1194 : ℝ) < 1194500/1000 by norm_num)).trans
    AdjacentUpper1194.bound

theorem first_upper : count 1175 1184 ≤ firstBoxes.length := by
  rw [first_size]
  exact count_le_of_prefix_bounds (by norm_num) (by norm_num)
    (show (792 : ℕ) ≤ count 0 1175 by
      exact_mod_cast ((AdjacentLower1175.bound).trans (open_prefix_le_count 1175)))
    prefix_upper_1184

theorem second_upper : count 1184 1194 ≤ secondBoxes.length := by
  rw [second_size]
  exact count_le_of_prefix_bounds (by norm_num) (by norm_num)
    (show (800 : ℕ) ≤ count 0 1184 by
      exact_mod_cast ((AdjacentLower1184.bound).trans (open_prefix_le_count 1184)))
    prefix_upper_1194

private theorem first_geometry :
    checkBrackets (1175*2^80) (1184*2^80) firstBoxes = true := by decide +kernel

private theorem second_geometry :
    checkBrackets (1184*2^80) (1194*2^80) secondBoxes = true := by decide +kernel

theorem first : Certified 1175 1184 (firstBoxes.map simpleBox) := by
  exact ZetaWindow.certified (by norm_num)
    (by norm_num [q80] : (1175 : ℝ) ≤ q80 (1175*2^80))
    (by norm_num [q80] : (q80 (1184*2^80) : ℝ) ≤ 1184)
    first_geometry PackedW000001R00000793.found first_upper

theorem second : Certified 1184 1194 (secondBoxes.map simpleBox) := by
  exact ZetaWindow.certified (by norm_num)
    (by norm_num [q80] : (1184 : ℝ) ≤ q80 (1184*2^80))
    (by norm_num [q80] : (q80 (1194*2^80) : ℝ) ≤ 1194)
    second_geometry AdjacentRows801.found second_upper

theorem first_count : count 1175 1184 = 8 := by
  exact (ZetaWindow.certify (lo := 1175) (hi := 1184)
    (by norm_num [q80]) (by norm_num [q80]) first_geometry
    PackedW000001R00000793.found first_upper).count.trans first_size

theorem second_count : count 1184 1194 = 9 := by
  exact (ZetaWindow.certify (lo := 1184) (hi := 1194)
    (by norm_num [q80]) (by norm_num [q80]) second_geometry
    AdjacentRows801.found second_upper).count.trans second_size

theorem merged : Certified 1175 1194
    (firstBoxes.map simpleBox ++ secondBoxes.map simpleBox) :=
  first.append second

theorem merged_count : count 1175 1194 = 17 := by
  have joined := count_append (by norm_num : (1175 : ℝ) ≤ 1184)
    (by norm_num : (1184 : ℝ) ≤ 1194)
  rw [first_count, second_count] at joined
  exact joined.symm

theorem valid : ValidZeroList 1175 1194
    (firstBoxes.map simpleBox ++ secondBoxes.map simpleBox) :=
  merged.valid_zero_list

#print axioms AdjacentLower1175.bound
#print axioms AdjacentUpper1184.bound
#print axioms AdjacentLower1184.bound
#print axioms AdjacentUpper1194.bound
#print axioms first
#print axioms second
#print axioms merged
#print axioms valid

end AdjacentWindowStageTwo
