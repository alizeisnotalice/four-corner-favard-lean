import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window44046 : fastPackedCompare row word 44046 512 false = true ∧ fastPackedPositive row word 44046 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44558 : fastPackedCompare row word 44558 512 false = true ∧ fastPackedPositive row word 44558 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45070 : fastPackedCompare row word 45070 512 false = true ∧ fastPackedPositive row word 45070 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45582 : fastPackedCompare row word 45582 512 false = true ∧ fastPackedPositive row word 45582 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
