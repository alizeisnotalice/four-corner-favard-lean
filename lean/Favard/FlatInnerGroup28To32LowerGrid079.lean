import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window154112 : fastPackedCompare row word 154112 512 false = true ∧ fastPackedPositive row word 154112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window154624 : fastPackedCompare row word 154624 512 false = true ∧ fastPackedPositive row word 154624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window155136 : fastPackedCompare row word 155136 512 false = true ∧ fastPackedPositive row word 155136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window155648 : fastPackedCompare row word 155648 512 false = true ∧ fastPackedPositive row word 155648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
