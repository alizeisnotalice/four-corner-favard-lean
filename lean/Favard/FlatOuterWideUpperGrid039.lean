import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window65510 : fastPackedCompare row word 65510 1 true = true ∧ fastPackedPositive row word 65510 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65511 : fastPackedCompare row word 65511 1 true = true ∧ fastPackedPositive row word 65511 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65512 : fastPackedCompare row word 65512 1 true = true ∧ fastPackedPositive row word 65512 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65513 : fastPackedCompare row word 65513 1 true = true ∧ fastPackedPositive row word 65513 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
