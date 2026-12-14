import Favard.RemainingExteriorRefinement
import Favard.CertifiedFirstBandEnd
import Favard.MiddleDualShortClosure
import Favard.FirstMiddleRows571To573
import Favard.DualRowsThirdOrdinaryClosure
import Favard.ThirdLeftSpatialWrapper
import Favard.RefinedThirdGapPrefix
import Favard.RefinedThirdGapExtendedPrefix
import Favard.RefinedThirdGapExtendedTail
import Favard.RefinedThirdGapMiddleExtended
import Favard.Power17J2Rate

/-! Use the complete first ordinary band and the next verified middle and third bands. -/
namespace Favard

theorem rate_certifiedPrefixThrough_118511_157969 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (118511/157969) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_14809_19751 hc) laggedFirstGap_rate_actual

theorem full_results_after_certified_first_band
    (hMiddleFirst : exteriorRateBound (59257/78983) (55/73))
    (hMiddleTail : ∀ g ∈ (ordinaryDualHoles .middle).drop 3,
      g ∉ certifiedMiddleDualHoles →
        exteriorRateBound g.1.slope g.2.slope)
    (hThirdRight : exteriorRateBound (4313/4327) (27631/27665))
    (hRefinedBefore : refinedSpatialInverseInput (331615/331937) (15353/15367))
    (hRefinedAfter : refinedSpatialInverseInput (2559/2561) (6911/6913))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_order_pieces
    (fun _ hc _ => rate_certifiedPrefixThrough_14809_19751 hc)
    laggedFirstGap_rate_actual
    (rate_middle_after_short_components (rate_middle_first_remainder_after_571_573 hMiddleFirst) hMiddleTail)
    Power17J2Rate.exteriorRate
    (exteriorRateBound_append
      (exteriorRateBound_append certified_rate_rows579_584
        exteriorRateBound_thirdOrdinaryRows535_537_492_497) hThirdRight)
    (exteriorRateBound_append refined_gap_three_extended_prefix_rate
      (exteriorRateBound_append
        (refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) hRefinedBefore)
        (exteriorRateBound_append refined_gap_three_middle_extended_rate
          (exteriorRateBound_append
            (refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) hRefinedAfter)
            refined_gap_three_extended_tail_rate))))
    hBalanced

end Favard
