import Favard.RemainingExteriorAfterEndpoint
import Favard.ThirdOrdinaryLeft
import Favard.ThirdOrdinaryRight
import Favard.ThirdGapBeforeLeft
import Favard.ThirdGapAfterRight

namespace Favard

theorem full_results_of_third_intervals
    (hThirdOrdinary : exteriorRateBound (13811/13837) (1535/1537))
    (hThirdGapBefore : refinedSpatialInverseInput (10363/10373) (15353/15367))
    (hThirdGapAfter : refinedSpatialInverseInput (2559/2561) (196579/196637))
    : OrderStatement ∧ LimitStatement :=
  full_results_of_remaining_exterior_certificates
    (exteriorRateBound_append verifiedThirdOrdinaryLeft (exteriorRateBound_append hThirdOrdinary verifiedThirdOrdinaryRight))
    (refinedSpatialInverseInput.append verifiedThirdGapBeforeLeft hThirdGapBefore)
    (refinedSpatialInverseInput.append hThirdGapAfter verifiedThirdGapAfterRight)

end Favard
