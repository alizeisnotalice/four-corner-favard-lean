import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 16 true = true ∧ fastPackedPositive row word 0 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 1 true = true ∧ fastPackedPositive row word 16 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17 : fastPackedCompare row word 17 1 true = true ∧ fastPackedPositive row word 17 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18 : fastPackedCompare row word 18 1 true = true ∧ fastPackedPositive row word 18 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
