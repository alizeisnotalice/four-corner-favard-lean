import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window73222 : fastPackedCompare row word 73222 512 false = true ∧ fastPackedPositive row word 73222 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73734 : fastPackedCompare row word 73734 512 false = true ∧ fastPackedPositive row word 73734 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74246 : fastPackedCompare row word 74246 512 false = true ∧ fastPackedPositive row word 74246 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74758 : fastPackedCompare row word 74758 512 false = true ∧ fastPackedPositive row word 74758 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
