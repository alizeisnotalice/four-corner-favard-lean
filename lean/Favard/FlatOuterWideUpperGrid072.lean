import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window114190 : fastPackedCompare row word 114190 512 true = true ∧ fastPackedPositive row word 114190 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114702 : fastPackedCompare row word 114702 512 true = true ∧ fastPackedPositive row word 114702 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115214 : fastPackedCompare row word 115214 512 true = true ∧ fastPackedPositive row word 115214 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115726 : fastPackedCompare row word 115726 512 true = true ∧ fastPackedPositive row word 115726 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
