import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window31248 : fastPackedCompare row word 31248 512 false = true ∧ fastPackedPositive row word 31248 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31760 : fastPackedCompare row word 31760 512 false = true ∧ fastPackedPositive row word 31760 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32272 : fastPackedCompare row word 32272 488 false = true ∧ fastPackedPositive row word 32272 488 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 1 false = true ∧ fastPackedPositive row word 32760 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
