import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window211456 : fastPackedCompare row word 211456 512 true = true ∧ fastPackedPositive row word 211456 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window211968 : fastPackedCompare row word 211968 512 true = true ∧ fastPackedPositive row word 211968 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window212480 : fastPackedCompare row word 212480 512 true = true ∧ fastPackedPositive row word 212480 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window212992 : fastPackedCompare row word 212992 512 true = true ∧ fastPackedPositive row word 212992 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
