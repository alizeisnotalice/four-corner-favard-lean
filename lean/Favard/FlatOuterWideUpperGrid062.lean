import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window98294 : fastPackedCompare row word 98294 1 true = true ∧ fastPackedPositive row word 98294 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98295 : fastPackedCompare row word 98295 1 true = true ∧ fastPackedPositive row word 98295 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98296 : fastPackedCompare row word 98296 16 true = true ∧ fastPackedPositive row word 98296 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98312 : fastPackedCompare row word 98312 1 true = true ∧ fastPackedPositive row word 98312 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
