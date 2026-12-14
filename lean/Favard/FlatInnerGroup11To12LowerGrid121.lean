import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window240128 : fastPackedCompare row word 240128 512 false = true ∧ fastPackedPositive row word 240128 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window240640 : fastPackedCompare row word 240640 512 false = true ∧ fastPackedPositive row word 240640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241152 : fastPackedCompare row word 241152 512 false = true ∧ fastPackedPositive row word 241152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241664 : fastPackedCompare row word 241664 512 false = true ∧ fastPackedPositive row word 241664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
