import Favard.Middle14Mesh2880Rows318To323
import Favard.Middle14Mesh5760Rows374To377
import Favard.Middle14Mesh11520Rows420To425
import Favard.Middle14Mesh23040Rows475To477
import Favard.Middle14Mesh46080Rows520To531

/-! The checked first 31 original ordinary rows of middle component 14. -/
namespace Favard

theorem rate_middle_dual_hole14_prefix : exteriorRateBound (1069/1091) (11431/11609) :=
  exteriorRateBound_append
    (exteriorRateBound_append rate_Middle14Mesh2880Rows318To323 rate_Middle14Mesh5760Rows374To377)
    (exteriorRateBound_append
      (exteriorRateBound_append rate_Middle14Mesh11520Rows420To425 rate_Middle14Mesh23040Rows475To477)
      rate_Middle14Mesh46080Rows520To531)

end Favard
