import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window22545 : fastPackedCompare row word 22545 1024 false = true ∧ fastPackedPositive row word 22545 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23569 : fastPackedCompare row word 23569 1024 false = true ∧ fastPackedPositive row word 23569 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24593 : fastPackedCompare row word 24593 1024 false = true ∧ fastPackedPositive row word 24593 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25617 : fastPackedCompare row word 25617 1024 false = true ∧ fastPackedPositive row word 25617 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26641 : fastPackedCompare row word 26641 1024 false = true ∧ fastPackedPositive row word 26641 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27665 : fastPackedCompare row word 27665 1024 false = true ∧ fastPackedPositive row word 27665 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28689 : fastPackedCompare row word 28689 1024 false = true ∧ fastPackedPositive row word 28689 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29713 : fastPackedCompare row word 29713 1024 false = true ∧ fastPackedPositive row word 29713 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
