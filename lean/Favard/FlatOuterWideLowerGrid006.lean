import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window5660 : fastPackedCompare row word 5660 512 false = true ∧ fastPackedPositive row word 5660 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6172 : fastPackedCompare row word 6172 512 false = true ∧ fastPackedPositive row word 6172 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6684 : fastPackedCompare row word 6684 512 false = true ∧ fastPackedPositive row word 6684 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7196 : fastPackedCompare row word 7196 512 false = true ∧ fastPackedPositive row word 7196 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
