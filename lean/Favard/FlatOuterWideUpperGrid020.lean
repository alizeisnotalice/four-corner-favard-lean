import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window32757 : fastPackedCompare row word 32757 1 true = true ∧ fastPackedPositive row word 32757 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32758 : fastPackedCompare row word 32758 1 true = true ∧ fastPackedPositive row word 32758 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32759 : fastPackedCompare row word 32759 1 true = true ∧ fastPackedPositive row word 32759 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 16 true = true ∧ fastPackedPositive row word 32760 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
