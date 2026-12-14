import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window92188 : fastPackedCompare row word 92188 512 true = true ∧ fastPackedPositive row word 92188 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92700 : fastPackedCompare row word 92700 512 true = true ∧ fastPackedPositive row word 92700 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93212 : fastPackedCompare row word 93212 512 true = true ∧ fastPackedPositive row word 93212 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93724 : fastPackedCompare row word 93724 512 true = true ∧ fastPackedPositive row word 93724 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
