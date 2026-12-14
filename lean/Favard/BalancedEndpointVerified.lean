import Favard.BalancedEndpointCheckedOuter
import Favard.BalancedFlatLastLower
import Favard.FlatRunMesh2097152From16To32UpperComplete

/-! Complete both balanced endpoint zones using checked flat and moment rows. -/
namespace Favard.BalancedRows

theorem flatInnerLast_upper :
    UpperChecked flatInnerMesh2097152From16To32 FlatRunMesh2097152From16To32Upper.v :=
  FlatRunMesh2097152From16To32Upper.grid_checked

theorem endpointFlatInput_zone1_verified :
    BalancedSchedule.EndpointFlatInput (12287/12289) 1 BalancedSchedule.zone1 :=
  endpointFlatInput_zone1_of_reduced_cover
    (innerFlatReducedRemaining_of_last ⟨_, _, flatInnerLast_lower, flatInnerLast_upper⟩)

end Favard.BalancedRows

namespace Favard.BalancedSchedule

theorem balancedEndpoint_rate_actual : exteriorRateBound (138221/138259) 1 :=
  balancedEndpoint_rate_of_innerFlat BalancedRows.endpointFlatInput_zone1_verified

end Favard.BalancedSchedule
