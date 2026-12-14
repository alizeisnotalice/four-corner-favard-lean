import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window96272 : fastPackedCompare row word 96272 512 false = true ∧ fastPackedPositive row word 96272 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96784 : fastPackedCompare row word 96784 512 false = true ∧ fastPackedPositive row word 96784 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97296 : fastPackedCompare row word 97296 512 false = true ∧ fastPackedPositive row word 97296 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97808 : fastPackedCompare row word 97808 488 false = true ∧ fastPackedPositive row word 97808 488 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
