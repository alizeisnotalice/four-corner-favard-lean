import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window118286 : fastPackedCompare row word 118286 512 true = true ∧ fastPackedPositive row word 118286 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118798 : fastPackedCompare row word 118798 512 true = true ∧ fastPackedPositive row word 118798 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119310 : fastPackedCompare row word 119310 512 true = true ∧ fastPackedPositive row word 119310 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119822 : fastPackedCompare row word 119822 512 true = true ∧ fastPackedPositive row word 119822 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
