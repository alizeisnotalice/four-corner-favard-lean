import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window3612 : fastPackedCompare row word 3612 512 true = true ∧ fastPackedPositive row word 3612 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4124 : fastPackedCompare row word 4124 512 true = true ∧ fastPackedPositive row word 4124 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4636 : fastPackedCompare row word 4636 512 true = true ∧ fastPackedPositive row word 4636 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5148 : fastPackedCompare row word 5148 512 true = true ∧ fastPackedPositive row word 5148 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
