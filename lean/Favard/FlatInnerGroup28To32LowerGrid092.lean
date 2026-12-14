import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window179208 : fastPackedCompare row word 179208 512 false = true ∧ fastPackedPositive row word 179208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179720 : fastPackedCompare row word 179720 512 false = true ∧ fastPackedPositive row word 179720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180232 : fastPackedCompare row word 180232 512 false = true ∧ fastPackedPositive row word 180232 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180744 : fastPackedCompare row word 180744 512 false = true ∧ fastPackedPositive row word 180744 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
