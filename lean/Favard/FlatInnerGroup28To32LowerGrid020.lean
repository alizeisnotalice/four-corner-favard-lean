import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window37896 : fastPackedCompare row word 37896 512 false = true ∧ fastPackedPositive row word 37896 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38408 : fastPackedCompare row word 38408 512 false = true ∧ fastPackedPositive row word 38408 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38920 : fastPackedCompare row word 38920 512 false = true ∧ fastPackedPositive row word 38920 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39432 : fastPackedCompare row word 39432 512 false = true ∧ fastPackedPositive row word 39432 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
