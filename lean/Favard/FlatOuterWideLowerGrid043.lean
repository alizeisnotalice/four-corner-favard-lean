import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window65556 : fastPackedCompare row word 65556 1 false = true ∧ fastPackedPositive row word 65556 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65557 : fastPackedCompare row word 65557 1 false = true ∧ fastPackedPositive row word 65557 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65558 : fastPackedCompare row word 65558 1 false = true ∧ fastPackedPositive row word 65558 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65559 : fastPackedCompare row word 65559 1 false = true ∧ fastPackedPositive row word 65559 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
