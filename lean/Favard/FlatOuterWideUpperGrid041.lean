import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window65518 : fastPackedCompare row word 65518 1 true = true ∧ fastPackedPositive row word 65518 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65519 : fastPackedCompare row word 65519 1 true = true ∧ fastPackedPositive row word 65519 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65520 : fastPackedCompare row word 65520 16 true = true ∧ fastPackedPositive row word 65520 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 16 true = true ∧ fastPackedPositive row word 65536 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
