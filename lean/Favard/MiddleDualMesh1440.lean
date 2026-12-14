import Favard.MiddleDualSuffix
import Favard.DualRows229Packed
import Favard.DualRows230Packed
import Favard.DualRows231Packed
import Favard.DualRows232Packed
import Favard.DualRows233Packed
import Favard.DualRows234Packed
import Favard.DualRows235Packed
import Favard.DualRows236Packed
import Favard.DualRows237Packed

/-! The second and third original middle-band dual components on the 1440 mesh. -/
noncomputable section
namespace Favard
open DualRows

private def secondRows : Fin 4 → Template :=
  ![row229Packed, row230Packed, row231Packed, row232Packed]

private def thirdRows : Fin 5 → Template :=
  ![row233Packed, row234Packed, row235Packed, row236Packed, row237Packed]

private theorem secondRows_checked (i : Fin 4) : Checked (secondRows i) := by
  fin_cases i
  · exact row229Packed_checked
  · exact row230Packed_checked
  · exact row231Packed_checked
  · exact row232Packed_checked

private theorem thirdRows_checked (i : Fin 5) : Checked (thirdRows i) := by
  fin_cases i
  · exact row233Packed_checked
  · exact row234Packed_checked
  · exact row235Packed_checked
  · exact row236Packed_checked
  · exact row237Packed_checked

private theorem secondRows_match (i : Fin 4) :
    (secondRows i).R = 1440 ∧ (secondRows i).A = 1866 + i.val ∧
      (secondRows i).B = 1866 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private theorem thirdRows_match (i : Fin 5) :
    (thirdRows i).R = 1440 ∧ (thirdRows i).A = 1871 + i.val ∧
      (thirdRows i).B = 1871 + i.val + 1 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

theorem spatialInverseSquareBound_middle_dual_second :
    spatialInverseSquareBound (1866/4320) (1870/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1866 3
    (by decide) secondRows secondRows_checked secondRows_match
  change spatialInverseSquareBound ((1866 : ℝ)/(3*1440)) ((1866+3+1)/(3*1440)) at h
  rw [show (1866 : ℝ)/(3*1440) = 1866/4320 by norm_num,
    show (1866+3+1 : ℝ)/(3*1440) = 1870/4320 by norm_num] at h
  exact @h

theorem spatialInverseSquareBound_middle_dual_third :
    spatialInverseSquareBound (1871/4320) (1876/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1871 4
    (by decide) thirdRows thirdRows_checked thirdRows_match
  change spatialInverseSquareBound ((1871 : ℝ)/(3*1440)) ((1871+4+1)/(3*1440)) at h
  rw [show (1871 : ℝ)/(3*1440) = 1871/4320 by norm_num,
    show (1871+4+1 : ℝ)/(3*1440) = 1876/4320 by norm_num] at h
  exact @h

theorem rate_middle_dual_second : exteriorRateBound (311/409) (187/245) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_middle_dual_second

theorem rate_middle_dual_third : exteriorRateBound (1871/2449) (469/611) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_middle_dual_third

/-- The 1440-mesh checks leave a shorter first component and the last twelve original components. -/
theorem rate_middle_of_dual_holes_after_mesh1440
    (hFirst : exteriorRateBound (118511/157969) (1859/2461))
    (hTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3, exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) := by
  apply rate_middle_of_remaining_dual_holes hFirst
  intro g hg
  let second : Cover.Pt × Cover.Pt := (⟨311,240⟩, ⟨187,144⟩)
  let third : Cover.Pt × Cover.Pt := (⟨1871,1440⟩, ⟨469,360⟩)
  change g ∈ second :: third :: (ordinaryDualHoles .middle).drop 3 at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · convert rate_middle_dual_second using 1 <;> norm_num [second, Cover.Pt.slope, Cover.Pt.val]
  rcases List.mem_cons.mp hg with rfl | hg
  · convert rate_middle_dual_third using 1 <;> norm_num [third, Cover.Pt.slope, Cover.Pt.val]
  exact hTail g hg

end Favard
