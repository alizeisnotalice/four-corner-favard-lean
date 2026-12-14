import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window27 : fastPackedCompare row word 27 1 false = true ∧ fastPackedPositive row word 27 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28 : fastPackedCompare row word 28 512 false = true ∧ fastPackedPositive row word 28 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window540 : fastPackedCompare row word 540 512 false = true ∧ fastPackedPositive row word 540 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1052 : fastPackedCompare row word 1052 512 false = true ∧ fastPackedPositive row word 1052 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
