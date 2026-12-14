import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window83461 : fastPackedCompare row word 83461 512 false = true ∧ fastPackedPositive row word 83461 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83973 : fastPackedCompare row word 83973 512 false = true ∧ fastPackedPositive row word 83973 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84485 : fastPackedCompare row word 84485 512 false = true ∧ fastPackedPositive row word 84485 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84997 : fastPackedCompare row word 84997 512 false = true ∧ fastPackedPositive row word 84997 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
