import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window18960 : fastPackedCompare row word 18960 512 false = true ∧ fastPackedPositive row word 18960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19472 : fastPackedCompare row word 19472 512 false = true ∧ fastPackedPositive row word 19472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19984 : fastPackedCompare row word 19984 512 false = true ∧ fastPackedPositive row word 19984 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20496 : fastPackedCompare row word 20496 512 false = true ∧ fastPackedPositive row word 20496 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
