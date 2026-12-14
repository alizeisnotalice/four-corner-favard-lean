import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window98294 : fastPackedCompare row word 98294 1 false = true ∧ fastPackedPositive row word 98294 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98295 : fastPackedCompare row word 98295 1 false = true ∧ fastPackedPositive row word 98295 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98296 : fastPackedCompare row word 98296 16 false = true ∧ fastPackedPositive row word 98296 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98312 : fastPackedCompare row word 98312 1 false = true ∧ fastPackedPositive row word 98312 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
