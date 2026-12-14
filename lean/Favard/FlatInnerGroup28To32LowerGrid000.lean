import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 14 false = true ∧ fastPackedPositive row word 0 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14 : fastPackedCompare row word 14 1 false = true ∧ fastPackedPositive row word 14 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15 : fastPackedCompare row word 15 1 false = true ∧ fastPackedPositive row word 15 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 512 false = true ∧ fastPackedPositive row word 16 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup28To32Lower
