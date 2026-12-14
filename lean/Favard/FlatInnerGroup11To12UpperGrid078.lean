import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window153600 : fastPackedCompare row word 153600 512 true = true ∧ fastPackedPositive row word 153600 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window154112 : fastPackedCompare row word 154112 512 true = true ∧ fastPackedPositive row word 154112 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window154624 : fastPackedCompare row word 154624 512 true = true ∧ fastPackedPositive row word 154624 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window155136 : fastPackedCompare row word 155136 512 true = true ∧ fastPackedPositive row word 155136 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
