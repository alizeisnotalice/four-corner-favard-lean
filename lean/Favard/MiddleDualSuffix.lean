import Favard.OrdinaryBandResidual
import Favard.CertifiedAdjacentRates
import Favard.DualRows224Packed
import Favard.DualRows225Packed
import Favard.DualRows226Packed
import Favard.DualRows227Packed
import Favard.DualRows228Packed

/-! The five checked rows at the right end of the first middle-band dual component. -/
noncomputable section
namespace Favard
open DualRows

private def middleDualSuffixRows : Fin 5 → Template :=
  ![row224Packed,row225Packed,row226Packed,row227Packed,row228Packed]

private theorem middle_dual_suffix_rows_checked (j : Fin 5) :
    Checked (middleDualSuffixRows j) := by
  fin_cases j
  · exact row224Packed_checked
  · exact row225Packed_checked
  · exact row226Packed_checked
  · exact row227Packed_checked
  · exact row228Packed_checked

private theorem middle_dual_suffix_rows_match (j : Fin 5) :
    (middleDualSuffixRows j).R = 1440 ∧
      (middleDualSuffixRows j).A = 1859+j.val ∧
      (middleDualSuffixRows j).B = 1859+j.val+1 := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

theorem spatialInverseSquareBound_middle_dual_suffix :
    spatialInverseSquareBound (1859/4320) (1864/4320) := by
  have h := @spatialInverseSquareBound_of_consecutive_rows 1440 1859 4
    (by norm_num) middleDualSuffixRows middle_dual_suffix_rows_checked middle_dual_suffix_rows_match
  change spatialInverseSquareBound ((1859 : ℝ)/(3*1440)) ((1859+4+1)/(3*1440)) at h
  rw [show (1859 : ℝ)/(3*1440) = 1859/4320 by norm_num,
    show (1859+4+1 : ℝ)/(3*1440) = 1864/4320 by norm_num] at h
  exact @h

theorem rate_middle_dual_suffix : exteriorRateBound (1859/2461) (233/307) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) spatialInverseSquareBound_middle_dual_suffix

/-- The checked suffix shortens the first missing component. The other fourteen
components retain their original endpoints. -/
theorem rate_middle_of_remaining_dual_holes
    (hFirst : exteriorRateBound (118511/157969) (1859/2461))
    (hRest : ∀ g ∈ (ordinaryDualHoles .middle).drop 1, exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) := by
  apply rate_middle_of_dual_holes
  intro g hg
  let first : Cover.Pt × Cover.Pt := (⟨118511,92160⟩, ⟨233,180⟩)
  change g ∈ first :: (ordinaryDualHoles .middle).drop 1 at hg
  rcases List.mem_cons.mp hg with rfl | hs
  · convert exteriorRateBound_append hFirst rate_middle_dual_suffix using 1 <;>
      norm_num [first,Cover.Pt.slope,Cover.Pt.val]
  · exact hRest g hs

end Favard
