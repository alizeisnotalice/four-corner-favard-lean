import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window101902 : fastPackedCompare row word 101902 512 false = true ∧ fastPackedPositive row word 101902 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102414 : fastPackedCompare row word 102414 512 false = true ∧ fastPackedPositive row word 102414 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102926 : fastPackedCompare row word 102926 512 false = true ∧ fastPackedPositive row word 102926 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103438 : fastPackedCompare row word 103438 512 false = true ∧ fastPackedPositive row word 103438 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
