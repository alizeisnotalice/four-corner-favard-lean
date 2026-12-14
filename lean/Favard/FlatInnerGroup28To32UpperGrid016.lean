import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window31248 : fastPackedCompare row word 31248 512 true = true ∧ fastPackedPositive row word 31248 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31760 : fastPackedCompare row word 31760 512 true = true ∧ fastPackedPositive row word 31760 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32272 : fastPackedCompare row word 32272 488 true = true ∧ fastPackedPositive row word 32272 488 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 1 true = true ∧ fastPackedPositive row word 32760 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
