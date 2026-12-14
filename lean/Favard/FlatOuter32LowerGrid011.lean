import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window80913 : fastPackedCompare row word 80913 1024 false = true ∧ fastPackedPositive row word 80913 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81937 : fastPackedCompare row word 81937 1024 false = true ∧ fastPackedPositive row word 81937 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82961 : fastPackedCompare row word 82961 1024 false = true ∧ fastPackedPositive row word 82961 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83985 : fastPackedCompare row word 83985 1024 false = true ∧ fastPackedPositive row word 83985 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85009 : fastPackedCompare row word 85009 1024 false = true ∧ fastPackedPositive row word 85009 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86033 : fastPackedCompare row word 86033 1024 false = true ∧ fastPackedPositive row word 86033 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87057 : fastPackedCompare row word 87057 1024 false = true ∧ fastPackedPositive row word 87057 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88081 : fastPackedCompare row word 88081 1024 false = true ∧ fastPackedPositive row word 88081 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
