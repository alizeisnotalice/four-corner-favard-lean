import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window37902 : fastPackedCompare row word 37902 512 false = true ∧ fastPackedPositive row word 37902 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38414 : fastPackedCompare row word 38414 512 false = true ∧ fastPackedPositive row word 38414 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38926 : fastPackedCompare row word 38926 512 false = true ∧ fastPackedPositive row word 38926 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39438 : fastPackedCompare row word 39438 512 false = true ∧ fastPackedPositive row word 39438 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
