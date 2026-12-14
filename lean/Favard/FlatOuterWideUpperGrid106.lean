import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window177166 : fastPackedCompare row word 177166 512 true = true ∧ fastPackedPositive row word 177166 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177678 : fastPackedCompare row word 177678 512 true = true ∧ fastPackedPositive row word 177678 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178190 : fastPackedCompare row word 178190 512 true = true ∧ fastPackedPositive row word 178190 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178702 : fastPackedCompare row word 178702 512 true = true ∧ fastPackedPositive row word 178702 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
