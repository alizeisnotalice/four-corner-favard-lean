import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window90140 : fastPackedCompare row word 90140 512 false = true ∧ fastPackedPositive row word 90140 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90652 : fastPackedCompare row word 90652 512 false = true ∧ fastPackedPositive row word 90652 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91164 : fastPackedCompare row word 91164 512 false = true ∧ fastPackedPositive row word 91164 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91676 : fastPackedCompare row word 91676 512 false = true ∧ fastPackedPositive row word 91676 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
