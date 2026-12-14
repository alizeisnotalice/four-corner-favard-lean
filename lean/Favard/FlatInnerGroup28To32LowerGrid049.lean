import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window94224 : fastPackedCompare row word 94224 512 false = true ∧ fastPackedPositive row word 94224 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94736 : fastPackedCompare row word 94736 512 false = true ∧ fastPackedPositive row word 94736 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95248 : fastPackedCompare row word 95248 512 false = true ∧ fastPackedPositive row word 95248 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95760 : fastPackedCompare row word 95760 512 false = true ∧ fastPackedPositive row word 95760 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
