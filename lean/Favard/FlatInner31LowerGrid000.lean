import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window0 : fastPackedCompare row word 0 15 false = true ∧ fastPackedPositive row word 0 15 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15 : fastPackedCompare row word 15 1 false = true ∧ fastPackedPositive row word 15 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16 : fastPackedCompare row word 16 1024 false = true ∧ fastPackedPositive row word 16 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1040 : fastPackedCompare row word 1040 1024 false = true ∧ fastPackedPositive row word 1040 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2064 : fastPackedCompare row word 2064 1024 false = true ∧ fastPackedPositive row word 2064 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3088 : fastPackedCompare row word 3088 1024 false = true ∧ fastPackedPositive row word 3088 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4112 : fastPackedCompare row word 4112 1024 false = true ∧ fastPackedPositive row word 4112 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5136 : fastPackedCompare row word 5136 1024 false = true ∧ fastPackedPositive row word 5136 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem last_zero : v (row.R-1) = 0 := by decide +kernel
end Favard.BalancedRows.FlatInner31Lower
