import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window89603 : fastPackedCompare row word 89603 512 false = true ∧ fastPackedPositive row word 89603 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90115 : fastPackedCompare row word 90115 512 false = true ∧ fastPackedPositive row word 90115 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90627 : fastPackedCompare row word 90627 512 false = true ∧ fastPackedPositive row word 90627 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91139 : fastPackedCompare row word 91139 512 false = true ∧ fastPackedPositive row word 91139 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
