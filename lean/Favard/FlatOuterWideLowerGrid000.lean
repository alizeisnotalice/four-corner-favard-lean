import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 16 false = true ∧ fastPackedPositive row word 0 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 1 false = true ∧ fastPackedPositive row word 16 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17 : fastPackedCompare row word 17 1 false = true ∧ fastPackedPositive row word 17 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18 : fastPackedCompare row word 18 1 false = true ∧ fastPackedPositive row word 18 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatOuterWideLower
