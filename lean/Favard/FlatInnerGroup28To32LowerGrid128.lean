import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window252928 : fastPackedCompare row word 252928 512 false = true ∧ fastPackedPositive row word 252928 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window253440 : fastPackedCompare row word 253440 512 false = true ∧ fastPackedPositive row word 253440 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window253952 : fastPackedCompare row word 253952 512 false = true ∧ fastPackedPositive row word 253952 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window254464 : fastPackedCompare row word 254464 512 false = true ∧ fastPackedPositive row word 254464 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
