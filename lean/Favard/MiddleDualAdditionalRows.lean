import Favard.MiddleDualShortRows
import Favard.DualRows255
import Favard.DualRows256
import Favard.DualRows257
import Favard.DualRows258
import Favard.DualRows271
import Favard.DualRows272
import Favard.DualRows273
import Favard.DualRows274
import Favard.DualRows275
import Favard.DualRows276
import Favard.DualRows277
import Favard.DualRows278
import Favard.DualRows279

/-! Additional original p=2 middle-hole certificates: the two-cell holes 10
and 11 and the nine-cell hole 13, all on the original 1440 mesh. -/
noncomputable section
namespace Favard
open DualRows

private def rowsHole10 : Fin 2 → Template := ![row255,row256]
private theorem rowsHole10_checked (i : Fin 2) : Checked (rowsHole10 i) := by
  fin_cases i
  · exact row255_checked
  · exact row256_checked
private theorem rowsHole10_match (i : Fin 2) :
    (rowsHole10 i).R = 1440 ∧ (rowsHole10 i).A = 2032 + i.val ∧
      (rowsHole10 i).B = 2032 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

private def rowsHole11 : Fin 2 → Template := ![row257,row258]
private theorem rowsHole11_checked (i : Fin 2) : Checked (rowsHole11 i) := by
  fin_cases i
  · exact row257_checked
  · exact row258_checked
private theorem rowsHole11_match (i : Fin 2) :
    (rowsHole11 i).R = 1440 ∧ (rowsHole11 i).A = 2039 + i.val ∧
      (rowsHole11 i).B = 2039 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

private def rowsHole13 : Fin 9 → Template :=
  ![row271,row272,row273,row274,row275,row276,row277,row278,row279]
private theorem rowsHole13_checked (i : Fin 9) : Checked (rowsHole13 i) := by
  fin_cases i
  · exact row271_checked
  · exact row272_checked
  · exact row273_checked
  · exact row274_checked
  · exact row275_checked
  · exact row276_checked
  · exact row277_checked
  · exact row278_checked
  · exact row279_checked
private theorem rowsHole13_match (i : Fin 9) :
    (rowsHole13 i).R = 1440 ∧ (rowsHole13 i).A = 2124 + i.val ∧
      (rowsHole13 i).B = 2124 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

private theorem spatial_hole10 : spatialInverseSquareBound (2032/4320) (2034/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2032 1 (by decide)
    rowsHole10 rowsHole10_checked rowsHole10_match
  change spatialInverseSquareBound ((2032:ℝ)/(3*1440)) ((2032+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num, show (2032+1+1:ℝ)=2034 by norm_num] at h
  exact @h
private theorem spatial_hole11 : spatialInverseSquareBound (2039/4320) (2041/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2039 1 (by decide)
    rowsHole11 rowsHole11_checked rowsHole11_match
  change spatialInverseSquareBound ((2039:ℝ)/(3*1440)) ((2039+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num, show (2039+1+1:ℝ)=2041 by norm_num] at h
  exact @h
private theorem spatial_hole13 : spatialInverseSquareBound (2124/4320) (2133/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2124 8 (by decide)
    rowsHole13 rowsHole13_checked rowsHole13_match
  change spatialInverseSquareBound ((2124:ℝ)/(3*1440)) ((2124+8+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num, show (2124+8+1:ℝ)=2133 by norm_num] at h
  exact @h

theorem rate_middle_dual_hole10 : exteriorRateBound (127/143) (113/127) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole10
theorem rate_middle_dual_hole11 : exteriorRateBound (2039/2281) (2041/2279) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole11
theorem rate_middle_dual_hole13 : exteriorRateBound (59/61) (79/81) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole13

#print axioms rate_middle_dual_hole10
#print axioms rate_middle_dual_hole11
#print axioms rate_middle_dual_hole13

end Favard
