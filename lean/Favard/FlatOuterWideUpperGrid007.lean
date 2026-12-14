import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window7708 : fastPackedCompare row word 7708 512 true = true ∧ fastPackedPositive row word 7708 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8220 : fastPackedCompare row word 8220 512 true = true ∧ fastPackedPositive row word 8220 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8732 : fastPackedCompare row word 8732 512 true = true ∧ fastPackedPositive row word 8732 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9244 : fastPackedCompare row word 9244 512 true = true ∧ fastPackedPositive row word 9244 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
