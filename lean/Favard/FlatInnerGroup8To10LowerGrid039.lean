import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window75269 : fastPackedCompare row word 75269 512 false = true ∧ fastPackedPositive row word 75269 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75781 : fastPackedCompare row word 75781 512 false = true ∧ fastPackedPositive row word 75781 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76293 : fastPackedCompare row word 76293 512 false = true ∧ fastPackedPositive row word 76293 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76805 : fastPackedCompare row word 76805 512 false = true ∧ fastPackedPositive row word 76805 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
