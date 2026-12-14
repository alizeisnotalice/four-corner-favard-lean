import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window65514 : fastPackedCompare row word 65514 1 false = true ∧ fastPackedPositive row word 65514 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65515 : fastPackedCompare row word 65515 1 false = true ∧ fastPackedPositive row word 65515 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65516 : fastPackedCompare row word 65516 1 false = true ∧ fastPackedPositive row word 65516 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65517 : fastPackedCompare row word 65517 1 false = true ∧ fastPackedPositive row word 65517 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
