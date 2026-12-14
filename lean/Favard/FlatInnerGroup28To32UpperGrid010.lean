import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window18960 : fastPackedCompare row word 18960 512 true = true ∧ fastPackedPositive row word 18960 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19472 : fastPackedCompare row word 19472 512 true = true ∧ fastPackedPositive row word 19472 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19984 : fastPackedCompare row word 19984 512 true = true ∧ fastPackedPositive row word 19984 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20496 : fastPackedCompare row word 20496 512 true = true ∧ fastPackedPositive row word 20496 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
