import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window23 : fastPackedCompare row word 23 1 true = true ∧ fastPackedPositive row word 23 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24 : fastPackedCompare row word 24 1 true = true ∧ fastPackedPositive row word 24 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25 : fastPackedCompare row word 25 1 true = true ∧ fastPackedPositive row word 25 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26 : fastPackedCompare row word 26 1 true = true ∧ fastPackedPositive row word 26 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
