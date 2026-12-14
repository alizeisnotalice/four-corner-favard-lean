import Favard.RemainingExteriorReduction
import Favard.CertifiedMesh23040Head
import Favard.LaggedFirstGapRunReduction
import Favard.MiddleDualAfterCorrelated
import Favard.RefinedGapRates

/-! Insert the certified exterior prefix, delayed history reduction and
two closed middle components into the original full-angle targets. -/
namespace Favard

theorem full_results_of_exterior_after_certified_components
    (hFirstTail : exteriorRateBound (5921/7903) (14809/19751))
    (hMiddleFirst : exteriorRateBound (118511/157969) (619/821))
    (hMiddleTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3,
      g ≠ ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt) →
        exteriorRateBound g.1.slope g.2.slope)
    (hRefined₂ : refinedSpatialInverseInput (45989/46171) (6899/6925))
    (hThird : exteriorRateBound (6899/6925) (27631/27665))
    (hRefined₃ : refinedSpatialInverseInput (27631/27665) (138221/138259))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_certified_prefix
    (fun c hc => rate_certifiedPrefixThrough_5921_7903 (c:=c) hc)
    hFirstTail laggedFirstGap_rate_actual
    (rate_middle_of_dual_holes_after_mesh2880 hMiddleFirst hMiddleTail)
    (refined_gap_two_rate_of_spatial hRefined₂) hThird
    (refined_gap_three_rate_of_spatial hRefined₃) hBalanced

end Favard
