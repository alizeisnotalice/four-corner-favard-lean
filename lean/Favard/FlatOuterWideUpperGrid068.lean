import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window105998 : fastPackedCompare row word 105998 512 true = true ∧ fastPackedPositive row word 105998 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106510 : fastPackedCompare row word 106510 512 true = true ∧ fastPackedPositive row word 106510 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107022 : fastPackedCompare row word 107022 512 true = true ∧ fastPackedPositive row word 107022 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107534 : fastPackedCompare row word 107534 512 true = true ∧ fastPackedPositive row word 107534 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
