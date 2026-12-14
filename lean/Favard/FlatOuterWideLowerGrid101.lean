import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window166926 : fastPackedCompare row word 166926 512 false = true ∧ fastPackedPositive row word 166926 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167438 : fastPackedCompare row word 167438 512 false = true ∧ fastPackedPositive row word 167438 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167950 : fastPackedCompare row word 167950 512 false = true ∧ fastPackedPositive row word 167950 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168462 : fastPackedCompare row word 168462 512 false = true ∧ fastPackedPositive row word 168462 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
