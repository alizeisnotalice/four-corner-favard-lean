import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window32780 : fastPackedCompare row word 32780 1 false = true ∧ fastPackedPositive row word 32780 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32781 : fastPackedCompare row word 32781 1 false = true ∧ fastPackedPositive row word 32781 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32782 : fastPackedCompare row word 32782 512 false = true ∧ fastPackedPositive row word 32782 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33294 : fastPackedCompare row word 33294 512 false = true ∧ fastPackedPositive row word 33294 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
