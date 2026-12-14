import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window121352 : fastPackedCompare row word 121352 512 true = true ∧ fastPackedPositive row word 121352 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121864 : fastPackedCompare row word 121864 512 true = true ∧ fastPackedPositive row word 121864 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122376 : fastPackedCompare row word 122376 512 true = true ∧ fastPackedPositive row word 122376 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122888 : fastPackedCompare row word 122888 512 true = true ∧ fastPackedPositive row word 122888 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
