import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window67612 : fastPackedCompare row word 67612 512 false = true ∧ fastPackedPositive row word 67612 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68124 : fastPackedCompare row word 68124 512 false = true ∧ fastPackedPositive row word 68124 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68636 : fastPackedCompare row word 68636 512 false = true ∧ fastPackedPositive row word 68636 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69148 : fastPackedCompare row word 69148 512 false = true ∧ fastPackedPositive row word 69148 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
