import Favard.CertifiedMesh23040Rows452To462
import Favard.CertifiedFirstTail515516

/-! The certified prefix followed by the two cells on the 46080 mesh. -/
noncomputable section
namespace Favard

theorem rate_certifiedPrefixThrough_29617_39503 {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (29617/39503) :=
  exteriorRateBound_append (rate_certifiedPrefixThrough_617_823 hc) certified_rate_rows515_516

theorem certified_slopeOrderThrough_29617_39503 : slopeOrderThrough (29617/39503) :=
  slopeOrderThrough_append (a:=617/823) (by norm_num) (by norm_num) (by norm_num)
    certified_slopeOrderThrough_617_823 certified_rate_rows515_516

end Favard
