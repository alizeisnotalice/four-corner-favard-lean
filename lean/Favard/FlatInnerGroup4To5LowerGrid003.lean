import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window5123 : fastPackedCompare row word 5123 512 false = true ∧ fastPackedPositive row word 5123 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5635 : fastPackedCompare row word 5635 512 false = true ∧ fastPackedPositive row word 5635 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6147 : fastPackedCompare row word 6147 512 false = true ∧ fastPackedPositive row word 6147 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6659 : fastPackedCompare row word 6659 512 false = true ∧ fastPackedPositive row word 6659 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
