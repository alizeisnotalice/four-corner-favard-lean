import Favard.BalancedEndpointCertifiedPositive
import Favard.BalancedFlatOuterWideChecked
import Favard.BalancedInverseOuterCompat

/-! Both outer spatial inputs of the balanced endpoint are now supplied by checked rows. -/
namespace Favard.BalancedSchedule

theorem endpointSpatialFifthInput_zone2_verified :
    EndpointSpatialFifthInput (138221/138259) (12287/12289) (265930/100000) := by
  have hlo : (138221/138259:ℝ)/(1+138221/138259) = 138221/276480 := by norm_num
  have hhi : (12287/12289:ℝ)/(1+12287/12289) = 12287/24576 := by norm_num
  simpa only [EndpointSpatialFifthInput,hlo,hhi] using balancedSpatialFifthZone2

theorem balancedEndpoint_rate_of_innerFlat
    (hFlat : EndpointFlatInput (12287/12289) 1 zone1) :
    exteriorRateBound (138221/138259) 1 :=
  balancedEndpoint_rate_of_flat_and_outer_fifth hFlat
    BalancedRows.endpointFlatInput_zone2_wide endpointSpatialFifthInput_zone2_verified

end Favard.BalancedSchedule
