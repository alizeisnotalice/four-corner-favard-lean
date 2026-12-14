import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window173070 : fastPackedCompare row word 173070 512 false = true ∧ fastPackedPositive row word 173070 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173582 : fastPackedCompare row word 173582 512 false = true ∧ fastPackedPositive row word 173582 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174094 : fastPackedCompare row word 174094 512 false = true ∧ fastPackedPositive row word 174094 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174606 : fastPackedCompare row word 174606 512 false = true ∧ fastPackedPositive row word 174606 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
