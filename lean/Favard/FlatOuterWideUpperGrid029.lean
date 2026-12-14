import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window46094 : fastPackedCompare row word 46094 512 true = true ∧ fastPackedPositive row word 46094 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window46606 : fastPackedCompare row word 46606 512 true = true ∧ fastPackedPositive row word 46606 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47118 : fastPackedCompare row word 47118 512 true = true ∧ fastPackedPositive row word 47118 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47630 : fastPackedCompare row word 47630 512 true = true ∧ fastPackedPositive row word 47630 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
