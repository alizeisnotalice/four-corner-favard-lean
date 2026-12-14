import Favard.AdjacentDualPrefix
import Favard.DualRows579To584

/-! Convert the exact consecutive spatial rows to the requested third-left slope interval. -/
namespace Favard

theorem certified_rate_rows579_584 : exteriorRateBound (6899/6925) (68993/69247) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    spatialInverseSquareBound_rows579_584

end Favard
