import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 5 false = true ∧ fastPackedPositive row word 0 5 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5 : fastPackedCompare row word 5 1 false = true ∧ fastPackedPositive row word 5 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6 : fastPackedCompare row word 6 512 false = true ∧ fastPackedPositive row word 6 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window518 : fastPackedCompare row word 518 512 false = true ∧ fastPackedPositive row word 518 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup11To12Lower
