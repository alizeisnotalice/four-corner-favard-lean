import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window65552 : fastPackedCompare row word 65552 512 false = true ∧ fastPackedPositive row word 65552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66064 : fastPackedCompare row word 66064 512 false = true ∧ fastPackedPositive row word 66064 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66576 : fastPackedCompare row word 66576 512 false = true ∧ fastPackedPositive row word 66576 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67088 : fastPackedCompare row word 67088 512 false = true ∧ fastPackedPositive row word 67088 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
