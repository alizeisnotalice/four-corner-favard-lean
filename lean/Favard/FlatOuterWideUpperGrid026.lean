import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window39950 : fastPackedCompare row word 39950 512 true = true ∧ fastPackedPositive row word 39950 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40462 : fastPackedCompare row word 40462 512 true = true ∧ fastPackedPositive row word 40462 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40974 : fastPackedCompare row word 40974 512 true = true ∧ fastPackedPositive row word 40974 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41486 : fastPackedCompare row word 41486 512 true = true ∧ fastPackedPositive row word 41486 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
