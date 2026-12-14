import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 16 false = true ∧ fastPackedPositive row word 0 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 1 false = true ∧ fastPackedPositive row word 16 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17 : fastPackedCompare row word 17 1024 false = true ∧ fastPackedPositive row word 17 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1041 : fastPackedCompare row word 1041 1024 false = true ∧ fastPackedPositive row word 1041 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2065 : fastPackedCompare row word 2065 1024 false = true ∧ fastPackedPositive row word 2065 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3089 : fastPackedCompare row word 3089 1024 false = true ∧ fastPackedPositive row word 3089 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4113 : fastPackedCompare row word 4113 1024 false = true ∧ fastPackedPositive row word 4113 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5137 : fastPackedCompare row word 5137 1024 false = true ∧ fastPackedPositive row word 5137 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatOuter32Lower
