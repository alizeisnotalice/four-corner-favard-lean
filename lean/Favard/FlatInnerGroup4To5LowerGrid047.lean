import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window91651 : fastPackedCompare row word 91651 512 false = true ∧ fastPackedPositive row word 91651 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92163 : fastPackedCompare row word 92163 512 false = true ∧ fastPackedPositive row word 92163 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92675 : fastPackedCompare row word 92675 512 false = true ∧ fastPackedPositive row word 92675 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93187 : fastPackedCompare row word 93187 512 false = true ∧ fastPackedPositive row word 93187 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
