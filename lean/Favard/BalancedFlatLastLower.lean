import Favard.BalancedFlatInnerReducedCover
import Favard.FlatRunMesh2097152From16To32LowerComplete

/-! The lower test for the final inner balanced flat row. -/
namespace Favard.BalancedRows

theorem flatInnerLast_lower :
    LowerChecked flatInnerMesh2097152From16To32 FlatRunMesh2097152From16To32Lower.v :=
  FlatRunMesh2097152From16To32Lower.grid_checked

end Favard.BalancedRows
