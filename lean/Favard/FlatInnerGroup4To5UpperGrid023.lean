import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window44546 : fastPackedCompare row word 44546 512 true = true ∧ fastPackedPositive row word 44546 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45058 : fastPackedCompare row word 45058 512 true = true ∧ fastPackedPositive row word 45058 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45570 : fastPackedCompare row word 45570 512 true = true ∧ fastPackedPositive row word 45570 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window46082 : fastPackedCompare row word 46082 512 true = true ∧ fastPackedPositive row word 46082 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
