import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window83459 : fastPackedCompare row word 83459 512 false = true ∧ fastPackedPositive row word 83459 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83971 : fastPackedCompare row word 83971 512 false = true ∧ fastPackedPositive row word 83971 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84483 : fastPackedCompare row word 84483 512 false = true ∧ fastPackedPositive row word 84483 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84995 : fastPackedCompare row word 84995 512 false = true ∧ fastPackedPositive row word 84995 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
