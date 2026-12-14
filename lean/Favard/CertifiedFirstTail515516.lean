import Favard.AdjacentDualPrefix
import Favard.PackedDual515516Band

/-! The contiguous two-cell second inverse moment interval on the first band's tail. -/
namespace Favard

theorem certified_rate_rows515_516 : exteriorRateBound (617/823) (29617/39503) :=
  exteriorRateBound_of_spatialInverseSquareBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun hε hε' => DualRows.inverseSquareBand515516 hε hε')

end Favard
