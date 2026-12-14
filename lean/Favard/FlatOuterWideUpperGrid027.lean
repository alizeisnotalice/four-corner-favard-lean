import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window41998 : fastPackedCompare row word 41998 512 true = true ∧ fastPackedPositive row word 41998 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window42510 : fastPackedCompare row word 42510 512 true = true ∧ fastPackedPositive row word 42510 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43022 : fastPackedCompare row word 43022 512 true = true ∧ fastPackedPositive row word 43022 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43534 : fastPackedCompare row word 43534 512 true = true ∧ fastPackedPositive row word 43534 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
