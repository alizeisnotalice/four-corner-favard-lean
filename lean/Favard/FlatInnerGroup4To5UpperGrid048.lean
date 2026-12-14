import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window93699 : fastPackedCompare row word 93699 512 true = true ∧ fastPackedPositive row word 93699 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94211 : fastPackedCompare row word 94211 512 true = true ∧ fastPackedPositive row word 94211 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94723 : fastPackedCompare row word 94723 512 true = true ∧ fastPackedPositive row word 94723 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95235 : fastPackedCompare row word 95235 512 true = true ∧ fastPackedPositive row word 95235 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
