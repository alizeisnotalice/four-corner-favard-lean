import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 3 false = true ∧ fastPackedPositive row word 0 3 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3 : fastPackedCompare row word 3 1 false = true ∧ fastPackedPositive row word 3 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4 : fastPackedCompare row word 4 512 false = true ∧ fastPackedPositive row word 4 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window516 : fastPackedCompare row word 516 512 false = true ∧ fastPackedPositive row word 516 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup6To8Lower
