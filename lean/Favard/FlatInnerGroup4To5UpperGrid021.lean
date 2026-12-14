import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window40450 : fastPackedCompare row word 40450 512 true = true ∧ fastPackedPositive row word 40450 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40962 : fastPackedCompare row word 40962 512 true = true ∧ fastPackedPositive row word 40962 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41474 : fastPackedCompare row word 41474 512 true = true ∧ fastPackedPositive row word 41474 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41986 : fastPackedCompare row word 41986 512 true = true ∧ fastPackedPositive row word 41986 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
