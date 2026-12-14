import Favard.ThirdCertificates
import Favard.Equivalent
import Favard.Decimal
import Favard.ThirdOrdinary27To28
import Favard.ThirdOrdinary29To31
import Favard.ThirdOrdinary32To35
import Favard.ThirdOrdinary36To39
import Favard.ThirdGapBeforeInterior
import Favard.ThirdGapAfter20To22
import Favard.ThirdGapAfter23To26
import Favard.ThirdGapAfter27To31
import Favard.ThirdGapAfter32To36
import Favard.ThirdGapAfter37To41
import Favard.ThirdGapAfter42To47

/-! Full-angle estimates for the deterministic four-corner approximants. -/
namespace Favard

theorem thirdOrdinaryRate : exteriorRateBound (13811/13837) (1535/1537) := by
  have step0 := exteriorRateBound_append verifiedThirdOrdinary27To28 verifiedThirdOrdinary29To31
  have step1 := exteriorRateBound_append step0 verifiedThirdOrdinary32To35
  have step2 := exteriorRateBound_append step1 verifiedThirdOrdinary36To39
  exact step2

theorem thirdGapAfterMoment : refinedSpatialInverseInput (2559/2561) (196579/196637) := by
  have step0 := refinedSpatialInverseInput.append verifiedThirdGapAfter20To22 verifiedThirdGapAfter23To26
  have step1 := refinedSpatialInverseInput.append step0 verifiedThirdGapAfter27To31
  have step2 := refinedSpatialInverseInput.append step1 verifiedThirdGapAfter32To36
  have step3 := refinedSpatialInverseInput.append step2 verifiedThirdGapAfter37To41
  have step4 := refinedSpatialInverseInput.append step3 verifiedThirdGapAfter42To47
  exact step4

theorem full_results : OrderStatement ∧ LimitStatement :=
  full_results_of_third_intervals thirdOrdinaryRate verifiedThirdGapBeforeInterior thirdGapAfterMoment

theorem favard_order : OrderStatement := full_results.1

theorem favard_limit : LimitStatement := full_results.2

theorem favard_asymptotic :
    Asymptotics.IsEquivalent Filter.atTop favardLength
      (fun n : ℕ => coefficient * Real.log n / n) :=
  equivalent_of_limit favard_limit

end Favard
