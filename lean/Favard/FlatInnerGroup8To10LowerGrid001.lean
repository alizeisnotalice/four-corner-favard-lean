import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window1029 : fastPackedCompare row word 1029 512 false = true ∧ fastPackedPositive row word 1029 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1541 : fastPackedCompare row word 1541 512 false = true ∧ fastPackedPositive row word 1541 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2053 : fastPackedCompare row word 2053 512 false = true ∧ fastPackedPositive row word 2053 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2565 : fastPackedCompare row word 2565 512 false = true ∧ fastPackedPositive row word 2565 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
