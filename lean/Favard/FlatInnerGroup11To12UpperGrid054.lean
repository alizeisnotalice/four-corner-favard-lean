import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window104451 : fastPackedCompare row word 104451 512 true = true ∧ fastPackedPositive row word 104451 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104963 : fastPackedCompare row word 104963 512 true = true ∧ fastPackedPositive row word 104963 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105475 : fastPackedCompare row word 105475 512 true = true ∧ fastPackedPositive row word 105475 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105987 : fastPackedCompare row word 105987 512 true = true ∧ fastPackedPositive row word 105987 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
