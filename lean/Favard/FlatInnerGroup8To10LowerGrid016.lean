import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window31749 : fastPackedCompare row word 31749 512 false = true ∧ fastPackedPositive row word 31749 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32261 : fastPackedCompare row word 32261 504 false = true ∧ fastPackedPositive row word 32261 504 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32765 : fastPackedCompare row word 32765 1 false = true ∧ fastPackedPositive row word 32765 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32766 : fastPackedCompare row word 32766 4 false = true ∧ fastPackedPositive row word 32766 4 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
