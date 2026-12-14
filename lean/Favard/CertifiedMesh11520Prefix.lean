import Favard.CertifiedMesh5760Prefix
import Favard.DualRows411To414

/-! Extension across the four consecutive rows on the 11520 mesh. -/
noncomputable section
namespace Favard

theorem certified_rate_mesh11520 : exteriorRateBound (7399/9881) (2467/3293) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) DualRows.inverseSquareRows411To414

theorem certified_slopeOrderThrough_2467_3293 : slopeOrderThrough (2467/3293) :=
  slopeOrderThrough_append (a:=7399/9881) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_7399_9881 certified_rate_mesh11520

theorem rate_certifiedPrefixThrough_2467_3293 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (2467/3293) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_7399_9881 hc) certified_rate_mesh11520

end Favard
