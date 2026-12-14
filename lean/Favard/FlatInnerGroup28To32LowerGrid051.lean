import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window98296 : fastPackedCompare row word 98296 1 false = true ∧ fastPackedPositive row word 98296 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98297 : fastPackedCompare row word 98297 14 false = true ∧ fastPackedPositive row word 98297 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98311 : fastPackedCompare row word 98311 1 false = true ∧ fastPackedPositive row word 98311 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98312 : fastPackedCompare row word 98312 512 false = true ∧ fastPackedPositive row word 98312 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
