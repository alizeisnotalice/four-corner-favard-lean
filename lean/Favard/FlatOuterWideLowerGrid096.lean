import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window163328 : fastPackedCompare row word 163328 498 false = true ∧ fastPackedPositive row word 163328 498 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163826 : fastPackedCompare row word 163826 1 false = true ∧ fastPackedPositive row word 163826 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163827 : fastPackedCompare row word 163827 1 false = true ∧ fastPackedPositive row word 163827 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163828 : fastPackedCompare row word 163828 1 false = true ∧ fastPackedPositive row word 163828 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
