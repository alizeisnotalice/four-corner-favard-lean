import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window9222 : fastPackedCompare row word 9222 512 false = true ∧ fastPackedPositive row word 9222 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9734 : fastPackedCompare row word 9734 512 false = true ∧ fastPackedPositive row word 9734 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10246 : fastPackedCompare row word 10246 512 false = true ∧ fastPackedPositive row word 10246 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10758 : fastPackedCompare row word 10758 512 false = true ∧ fastPackedPositive row word 10758 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
