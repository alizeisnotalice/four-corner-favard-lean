import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window5125 : fastPackedCompare row word 5125 512 false = true ∧ fastPackedPositive row word 5125 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5637 : fastPackedCompare row word 5637 512 false = true ∧ fastPackedPositive row word 5637 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6149 : fastPackedCompare row word 6149 512 false = true ∧ fastPackedPositive row word 6149 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6661 : fastPackedCompare row word 6661 512 false = true ∧ fastPackedPositive row word 6661 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
