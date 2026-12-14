import Favard.MiddleDualAfterCorrelated
import Favard.MiddleDualMesh5760Bridge
import Favard.CorrelatedMiddle3Exterior
import Favard.MiddleDualAdditionalRows
import Favard.MiddleDualHole12Complete

/-! Remove the closed components from the remaining middle dual requirements. -/
namespace Favard

/-- These connected components of the archive have full rate proofs. -/
def certifiedMiddleDualHoles : List (Cover.Pt × Cover.Pt) := [
  (⟨959,720⟩, ⟨961,720⟩),
  (⟨641,480⟩, ⟨481,360⟩),
  (⟨1931,1440⟩, ⟨1933,1440⟩),
  (⟨967,720⟩, ⟨1939,1440⟩),
  (⟨1943,1440⟩, ⟨389,288⟩),
  (⟨1963,1440⟩, ⟨131,96⟩),
  (⟨403,288⟩, ⟨2017,1440⟩),
  (⟨127,90⟩, ⟨113,80⟩),
  (⟨2039,1440⟩, ⟨2041,1440⟩),
  (⟨521,360⟩, ⟨529,360⟩),
  (⟨59,40⟩, ⟨237,160⟩)]

private theorem rate_of_certifiedMiddleDualHole {g : Cover.Pt × Cover.Pt}
    (hg : g ∈ certifiedMiddleDualHoles) : exteriorRateBound g.1.slope g.2.slope := by
  simp only [certifiedMiddleDualHoles,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · convert DualCorrelated.rate_middleHole3 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole4 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole5 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert DualCorrelated.rate_middleHole6 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole7 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole8 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole9 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole10 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole11 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole12 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]
  · convert rate_middle_dual_hole13 using 1 <;> norm_num [Cover.Pt.slope,Cover.Pt.val]

theorem rate_middle_after_short_components
    (hFirst : exteriorRateBound (118511/157969) (55/73))
    (hTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3, g ∉ certifiedMiddleDualHoles →
      exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) := by
  classical
  apply rate_middle_of_dual_holes_after_mesh2880
    (exteriorRateBound_append hFirst rate_middle_dual_mesh5760)
  intro g hg _
  by_cases hh : g ∈ certifiedMiddleDualHoles
  · exact rate_of_certifiedMiddleDualHole hh
  · exact hTail g hg hh

end Favard
