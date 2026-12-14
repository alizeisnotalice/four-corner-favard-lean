import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window75804 : fastPackedCompare row word 75804 512 false = true ∧ fastPackedPositive row word 75804 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76316 : fastPackedCompare row word 76316 512 false = true ∧ fastPackedPositive row word 76316 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76828 : fastPackedCompare row word 76828 512 false = true ∧ fastPackedPositive row word 76828 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window77340 : fastPackedCompare row word 77340 512 false = true ∧ fastPackedPositive row word 77340 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
