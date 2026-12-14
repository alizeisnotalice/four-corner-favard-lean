import Favard.MiddleDualHole14Prefix
import Favard.Middle14Mixed
import Favard.Middle14Mesh92160Rows574To578

namespace Favard

/-- The exterior rate over the final ordinary component of the middle band. -/
theorem rate_middle_dual_hole14_actual : exteriorRateBound (1069/1091) (45989/46171) :=
  exteriorRateBound_append rate_middle_dual_hole14_prefix
    (exteriorRateBound_append exteriorRateBound_middle14Mixed
      rate_Middle14Mesh92160Rows574To578)

end Favard
