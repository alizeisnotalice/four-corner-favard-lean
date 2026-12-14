import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 4 false = true ∧ fastPackedPositive row word 0 4 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4 : fastPackedCompare row word 4 1 false = true ∧ fastPackedPositive row word 4 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5 : fastPackedCompare row word 5 512 false = true ∧ fastPackedPositive row word 5 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window517 : fastPackedCompare row word 517 512 false = true ∧ fastPackedPositive row word 517 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup8To10Lower
