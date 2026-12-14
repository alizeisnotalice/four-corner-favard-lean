import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window182787 : fastPackedCompare row word 182787 512 true = true ∧ fastPackedPositive row word 182787 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183299 : fastPackedCompare row word 183299 512 true = true ∧ fastPackedPositive row word 183299 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183811 : fastPackedCompare row word 183811 512 true = true ∧ fastPackedPositive row word 183811 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184323 : fastPackedCompare row word 184323 512 true = true ∧ fastPackedPositive row word 184323 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
