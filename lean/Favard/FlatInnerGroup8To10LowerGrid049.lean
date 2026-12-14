import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window95749 : fastPackedCompare row word 95749 512 false = true ∧ fastPackedPositive row word 95749 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96261 : fastPackedCompare row word 96261 512 false = true ∧ fastPackedPositive row word 96261 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96773 : fastPackedCompare row word 96773 512 false = true ∧ fastPackedPositive row word 96773 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97285 : fastPackedCompare row word 97285 512 false = true ∧ fastPackedPositive row word 97285 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
