import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window48142 : fastPackedCompare row word 48142 512 false = true ∧ fastPackedPositive row word 48142 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48654 : fastPackedCompare row word 48654 512 false = true ∧ fastPackedPositive row word 48654 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49166 : fastPackedCompare row word 49166 512 false = true ∧ fastPackedPositive row word 49166 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49678 : fastPackedCompare row word 49678 512 false = true ∧ fastPackedPositive row word 49678 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
