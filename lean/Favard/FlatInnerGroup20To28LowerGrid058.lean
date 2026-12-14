import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window105991 : fastPackedCompare row word 105991 512 false = true ∧ fastPackedPositive row word 105991 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106503 : fastPackedCompare row word 106503 512 false = true ∧ fastPackedPositive row word 106503 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107015 : fastPackedCompare row word 107015 512 false = true ∧ fastPackedPositive row word 107015 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107527 : fastPackedCompare row word 107527 512 false = true ∧ fastPackedPositive row word 107527 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
