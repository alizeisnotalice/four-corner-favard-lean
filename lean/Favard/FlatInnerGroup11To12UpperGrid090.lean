import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window176643 : fastPackedCompare row word 176643 512 true = true ∧ fastPackedPositive row word 176643 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177155 : fastPackedCompare row word 177155 512 true = true ∧ fastPackedPositive row word 177155 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177667 : fastPackedCompare row word 177667 512 true = true ∧ fastPackedPositive row word 177667 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178179 : fastPackedCompare row word 178179 512 true = true ∧ fastPackedPositive row word 178179 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
