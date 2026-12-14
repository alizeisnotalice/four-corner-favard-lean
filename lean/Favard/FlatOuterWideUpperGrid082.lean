import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window134656 : fastPackedCompare row word 134656 512 true = true ∧ fastPackedPositive row word 134656 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window135168 : fastPackedCompare row word 135168 512 true = true ∧ fastPackedPositive row word 135168 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window135680 : fastPackedCompare row word 135680 512 true = true ∧ fastPackedPositive row word 135680 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136192 : fastPackedCompare row word 136192 512 true = true ∧ fastPackedPositive row word 136192 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
