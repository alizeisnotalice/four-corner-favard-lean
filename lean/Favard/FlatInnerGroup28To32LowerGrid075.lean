import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window145920 : fastPackedCompare row word 145920 512 false = true ∧ fastPackedPositive row word 145920 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window146432 : fastPackedCompare row word 146432 512 false = true ∧ fastPackedPositive row word 146432 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window146944 : fastPackedCompare row word 146944 512 false = true ∧ fastPackedPositive row word 146944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window147456 : fastPackedCompare row word 147456 512 false = true ∧ fastPackedPositive row word 147456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
