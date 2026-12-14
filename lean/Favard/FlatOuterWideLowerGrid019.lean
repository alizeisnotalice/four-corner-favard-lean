import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window32284 : fastPackedCompare row word 32284 470 false = true ∧ fastPackedPositive row word 32284 470 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32754 : fastPackedCompare row word 32754 1 false = true ∧ fastPackedPositive row word 32754 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32755 : fastPackedCompare row word 32755 1 false = true ∧ fastPackedPositive row word 32755 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32756 : fastPackedCompare row word 32756 1 false = true ∧ fastPackedPositive row word 32756 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
