import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window193026 : fastPackedCompare row word 193026 512 true = true ∧ fastPackedPositive row word 193026 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193538 : fastPackedCompare row word 193538 512 true = true ∧ fastPackedPositive row word 193538 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194050 : fastPackedCompare row word 194050 512 true = true ∧ fastPackedPositive row word 194050 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194562 : fastPackedCompare row word 194562 512 true = true ∧ fastPackedPositive row word 194562 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
