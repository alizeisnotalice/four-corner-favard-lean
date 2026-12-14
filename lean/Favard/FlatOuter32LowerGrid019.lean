import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window143360 : fastPackedCompare row word 143360 1024 false = true ∧ fastPackedPositive row word 143360 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window144384 : fastPackedCompare row word 144384 1024 false = true ∧ fastPackedPositive row word 144384 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window145408 : fastPackedCompare row word 145408 1024 false = true ∧ fastPackedPositive row word 145408 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window146432 : fastPackedCompare row word 146432 1024 false = true ∧ fastPackedPositive row word 146432 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window147456 : fastPackedCompare row word 147456 1024 false = true ∧ fastPackedPositive row word 147456 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148480 : fastPackedCompare row word 148480 1024 false = true ∧ fastPackedPositive row word 148480 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window149504 : fastPackedCompare row word 149504 1024 false = true ∧ fastPackedPositive row word 149504 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window150528 : fastPackedCompare row word 150528 1024 false = true ∧ fastPackedPositive row word 150528 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
