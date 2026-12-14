import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window73222 : fastPackedCompare row word 73222 512 true = true ∧ fastPackedPositive row word 73222 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73734 : fastPackedCompare row word 73734 512 true = true ∧ fastPackedPositive row word 73734 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74246 : fastPackedCompare row word 74246 512 true = true ∧ fastPackedPositive row word 74246 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74758 : fastPackedCompare row word 74758 512 true = true ∧ fastPackedPositive row word 74758 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
