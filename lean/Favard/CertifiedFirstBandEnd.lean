import Favard.CertifiedFirstBandTo29617
import Favard.CertifiedFinalFirstBandRows

/-! The first exterior band with its final four cells on the 92160 mesh. -/
noncomputable section
namespace Favard

theorem rate_certifiedPrefixThrough_14809_19751 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (14809/19751) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_29617_39503 hc) rate_rows567_570

theorem certified_slopeOrderThrough_14809_19751 : slopeOrderThrough (14809/19751) :=
  slopeOrderThrough_append (a:=29617/39503) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_29617_39503 rate_rows567_570

end Favard
