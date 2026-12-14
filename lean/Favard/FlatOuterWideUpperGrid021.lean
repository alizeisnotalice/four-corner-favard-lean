import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window32776 : fastPackedCompare row word 32776 1 true = true ∧ fastPackedPositive row word 32776 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32777 : fastPackedCompare row word 32777 1 true = true ∧ fastPackedPositive row word 32777 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32778 : fastPackedCompare row word 32778 1 true = true ∧ fastPackedPositive row word 32778 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32779 : fastPackedCompare row word 32779 1 true = true ∧ fastPackedPositive row word 32779 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
