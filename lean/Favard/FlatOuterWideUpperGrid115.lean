import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window195598 : fastPackedCompare row word 195598 512 true = true ∧ fastPackedPositive row word 195598 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196110 : fastPackedCompare row word 196110 498 true = true ∧ fastPackedPositive row word 196110 498 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 true = true ∧ fastPackedPositive row word 196608 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window197120 : fastPackedCompare row word 197120 512 true = true ∧ fastPackedPositive row word 197120 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
