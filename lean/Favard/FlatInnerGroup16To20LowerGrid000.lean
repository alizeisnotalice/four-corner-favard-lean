import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 8 false = true ∧ fastPackedPositive row word 0 8 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8 : fastPackedCompare row word 8 1 false = true ∧ fastPackedPositive row word 8 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9 : fastPackedCompare row word 9 1 false = true ∧ fastPackedPositive row word 9 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10 : fastPackedCompare row word 10 512 false = true ∧ fastPackedPositive row word 10 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInnerGroup16To20Lower
