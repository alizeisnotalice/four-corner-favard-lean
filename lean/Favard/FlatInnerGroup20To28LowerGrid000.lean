import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 10 false = true ∧ fastPackedPositive row word 0 10 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10 : fastPackedCompare row word 10 1 false = true ∧ fastPackedPositive row word 10 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11 : fastPackedCompare row word 11 1 false = true ∧ fastPackedPositive row word 11 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12 : fastPackedCompare row word 12 1 false = true ∧ fastPackedPositive row word 12 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup20To28Lower
