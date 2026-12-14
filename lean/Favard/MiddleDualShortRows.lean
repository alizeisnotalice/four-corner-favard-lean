import Favard.AdjacentDualPrefix
import Favard.DualRows241
import Favard.DualRows242
import Favard.DualRows243
import Favard.DualRows249
import Favard.DualRows250
import Favard.DualRows251
import Favard.DualRows252
import Favard.DualRows253
import Favard.DualRows254
import Favard.OrdinaryBandResidual

/-! Original p=2 Favard rows 241--243 and 249--254, covering ordinary
middle-dual holes 4, 5, 7, 8, and 9 on the 1440 mesh. -/
noncomputable section
namespace Favard
open DualRows

private def rowsHole4 : Fin 1 → Template := ![row241]
private theorem rowsHole4_checked (i : Fin 1) : Checked (rowsHole4 i) := by
  fin_cases i
  exact row241_checked
private theorem rowsHole4_match (i : Fin 1) :
    (rowsHole4 i).R = 1440 ∧ (rowsHole4 i).A = 1923 + i.val ∧
      (rowsHole4 i).B = 1923 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private def rowsHole5 : Fin 2 → Template := ![row242, row243]
private theorem rowsHole5_checked (i : Fin 2) : Checked (rowsHole5 i) := by
  fin_cases i
  · exact row242_checked
  · exact row243_checked
private theorem rowsHole5_match (i : Fin 2) :
    (rowsHole5 i).R = 1440 ∧ (rowsHole5 i).A = 1931 + i.val ∧
      (rowsHole5 i).B = 1931 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private def rowsHole7 : Fin 2 → Template := ![row249, row250]
private theorem rowsHole7_checked (i : Fin 2) : Checked (rowsHole7 i) := by
  fin_cases i
  · exact row249_checked
  · exact row250_checked
private theorem rowsHole7_match (i : Fin 2) :
    (rowsHole7 i).R = 1440 ∧ (rowsHole7 i).A = 1943 + i.val ∧
      (rowsHole7 i).B = 1943 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private def rowsHole8 : Fin 2 → Template := ![row251, row252]
private theorem rowsHole8_checked (i : Fin 2) : Checked (rowsHole8 i) := by
  fin_cases i
  · exact row251_checked
  · exact row252_checked
private theorem rowsHole8_match (i : Fin 2) :
    (rowsHole8 i).R = 1440 ∧ (rowsHole8 i).A = 1963 + i.val ∧
      (rowsHole8 i).B = 1963 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private def rowsHole9 : Fin 2 → Template := ![row253, row254]
private theorem rowsHole9_checked (i : Fin 2) : Checked (rowsHole9 i) := by
  fin_cases i
  · exact row253_checked
  · exact row254_checked
private theorem rowsHole9_match (i : Fin 2) :
    (rowsHole9 i).R = 1440 ∧ (rowsHole9 i).A = 2015 + i.val ∧
      (rowsHole9 i).B = 2015 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private theorem spatial_hole4 : spatialInverseSquareBound (1923/4320) (1924/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1923 0 (by decide)
    rowsHole4 rowsHole4_checked rowsHole4_match
  change spatialInverseSquareBound ((1923:ℝ)/(3*1440)) ((1923+0+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num,
    show (1923+0+1:ℝ)=1924 by norm_num] at h
  exact @h
private theorem spatial_hole5 : spatialInverseSquareBound (1931/4320) (1933/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1931 1 (by decide)
    rowsHole5 rowsHole5_checked rowsHole5_match
  change spatialInverseSquareBound ((1931:ℝ)/(3*1440)) ((1931+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num,
    show (1931+1+1:ℝ)=1933 by norm_num] at h
  exact @h
private theorem spatial_hole7 : spatialInverseSquareBound (1943/4320) (1945/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1943 1 (by decide)
    rowsHole7 rowsHole7_checked rowsHole7_match
  change spatialInverseSquareBound ((1943:ℝ)/(3*1440)) ((1943+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num,
    show (1943+1+1:ℝ)=1945 by norm_num] at h
  exact @h
private theorem spatial_hole8 : spatialInverseSquareBound (1963/4320) (1965/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1963 1 (by decide)
    rowsHole8 rowsHole8_checked rowsHole8_match
  change spatialInverseSquareBound ((1963:ℝ)/(3*1440)) ((1963+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num,
    show (1963+1+1:ℝ)=1965 by norm_num] at h
  exact @h
private theorem spatial_hole9 : spatialInverseSquareBound (2015/4320) (2017/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 2015 1 (by decide)
    rowsHole9 rowsHole9_checked rowsHole9_match
  change spatialInverseSquareBound ((2015:ℝ)/(3*1440)) ((2015+1+1)/(3*1440)) at h
  rw [show (3*1440:ℝ)=4320 by norm_num,
    show (2015+1+1:ℝ)=2017 by norm_num] at h
  exact @h

theorem rate_middle_dual_hole4 : exteriorRateBound (641/799) (481/599) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole4
theorem rate_middle_dual_hole5 : exteriorRateBound (1931/2389) (1933/2387) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole5
theorem rate_middle_dual_hole7 : exteriorRateBound (1943/2377) (389/475) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole7
theorem rate_middle_dual_hole8 : exteriorRateBound (1963/2357) (131/157) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole8
theorem rate_middle_dual_hole9 : exteriorRateBound (403/461) (2017/2303) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) spatial_hole9

#print axioms rate_middle_dual_hole4
#print axioms rate_middle_dual_hole5
#print axioms rate_middle_dual_hole7
#print axioms rate_middle_dual_hole8
#print axioms rate_middle_dual_hole9

end Favard
