import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 2 false = true ∧ fastPackedPositive row word 0 2 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2 : fastPackedCompare row word 2 1 false = true ∧ fastPackedPositive row word 2 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3 : fastPackedCompare row word 3 512 false = true ∧ fastPackedPositive row word 3 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window515 : fastPackedCompare row word 515 512 false = true ∧ fastPackedPositive row word 515 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup5To6Lower
