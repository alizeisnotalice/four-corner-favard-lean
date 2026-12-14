import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window111112 : fastPackedCompare row word 111112 512 false = true ∧ fastPackedPositive row word 111112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111624 : fastPackedCompare row word 111624 512 false = true ∧ fastPackedPositive row word 111624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112136 : fastPackedCompare row word 112136 512 false = true ∧ fastPackedPositive row word 112136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112648 : fastPackedCompare row word 112648 512 false = true ∧ fastPackedPositive row word 112648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
