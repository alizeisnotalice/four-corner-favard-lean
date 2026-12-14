import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window25603 : fastPackedCompare row word 25603 512 true = true ∧ fastPackedPositive row word 25603 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26115 : fastPackedCompare row word 26115 512 true = true ∧ fastPackedPositive row word 26115 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26627 : fastPackedCompare row word 26627 512 true = true ∧ fastPackedPositive row word 26627 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27139 : fastPackedCompare row word 27139 512 true = true ∧ fastPackedPositive row word 27139 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
