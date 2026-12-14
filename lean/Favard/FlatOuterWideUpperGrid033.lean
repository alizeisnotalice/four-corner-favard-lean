import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window54286 : fastPackedCompare row word 54286 512 true = true ∧ fastPackedPositive row word 54286 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54798 : fastPackedCompare row word 54798 512 true = true ∧ fastPackedPositive row word 54798 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55310 : fastPackedCompare row word 55310 512 true = true ∧ fastPackedPositive row word 55310 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55822 : fastPackedCompare row word 55822 512 true = true ∧ fastPackedPositive row word 55822 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
