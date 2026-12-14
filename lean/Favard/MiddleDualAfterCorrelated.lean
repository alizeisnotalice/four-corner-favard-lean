import Favard.MiddleDualMesh1440
import Favard.CorrelatedDual244MiddleHole
import Favard.MiddleDualMesh2880Bridge

/-! Remove the certified seventh component from the remaining middle band input. -/
namespace Favard

theorem rate_middle_of_dual_holes_after_correlated
    (hFirst : exteriorRateBound (118511/157969) (1859/2461))
    (hTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3,
      g ≠ ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt) →
        exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) := by
  classical
  apply rate_middle_of_dual_holes_after_mesh1440 hFirst
  intro g hg
  by_cases h : g = ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt)
  · subst g
    convert DualCorrelated.rate_middleHole6 using 1 <;>
      norm_num [Cover.Pt.slope,Cover.Pt.val]
  · exact hTail g hg h

theorem rate_middle_of_dual_holes_after_mesh2880
    (hFirst : exteriorRateBound (118511/157969) (619/821))
    (hTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3,
      g ≠ ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt) →
        exteriorRateBound g.1.slope g.2.slope) :
    exteriorRateBound (118511/157969) (45989/46171) :=
  rate_middle_of_dual_holes_after_correlated
    (exteriorRateBound_append hFirst rate_middle_dual_mesh2880) hTail

end Favard
