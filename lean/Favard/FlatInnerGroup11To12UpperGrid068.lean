import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window133120 : fastPackedCompare row word 133120 512 true = true ∧ fastPackedPositive row word 133120 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window133632 : fastPackedCompare row word 133632 512 true = true ∧ fastPackedPositive row word 133632 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window134144 : fastPackedCompare row word 134144 512 true = true ∧ fastPackedPositive row word 134144 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window134656 : fastPackedCompare row word 134656 512 true = true ∧ fastPackedPositive row word 134656 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
