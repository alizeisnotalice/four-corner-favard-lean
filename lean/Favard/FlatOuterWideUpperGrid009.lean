import Favard.FlatOuterWideUpper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideUpper
open FlatLanes

theorem window11804 : fastPackedCompare row word 11804 512 true = true ∧ fastPackedPositive row word 11804 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12316 : fastPackedCompare row word 12316 512 true = true ∧ fastPackedPositive row word 12316 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12828 : fastPackedCompare row word 12828 512 true = true ∧ fastPackedPositive row word 12828 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13340 : fastPackedCompare row word 13340 512 true = true ∧ fastPackedPositive row word 13340 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideUpper
