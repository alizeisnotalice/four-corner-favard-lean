import Favard.FirstMiddleRows571To573
import Favard.FirstMiddleRows517To519
import Favard.FirstMiddleRows463To474
import Favard.FirstMiddleRows415To419
import Favard.FirstMiddleRows337To348

/-! The full first middle ordinary component from the original archive. -/
namespace Favard

theorem rate_middle_first_verified_remainder : exteriorRateBound (59257/78983) (55/73) :=
  exteriorRateBound_append rate_middle_first_517To519
    (exteriorRateBound_append rate_middle_first_463To474
      (exteriorRateBound_append rate_middle_first_415To419 rate_middle_first_337To348))

theorem rate_middle_first_ordinary_actual : exteriorRateBound (118511/157969) (55/73) :=
  rate_middle_first_remainder_after_571_573 rate_middle_first_verified_remainder

end Favard
