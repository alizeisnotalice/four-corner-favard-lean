import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window528 : fastPackedCompare row word 528 512 false = true ∧ fastPackedPositive row word 528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1040 : fastPackedCompare row word 1040 512 false = true ∧ fastPackedPositive row word 1040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1552 : fastPackedCompare row word 1552 512 false = true ∧ fastPackedPositive row word 1552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2064 : fastPackedCompare row word 2064 512 false = true ∧ fastPackedPositive row word 2064 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
