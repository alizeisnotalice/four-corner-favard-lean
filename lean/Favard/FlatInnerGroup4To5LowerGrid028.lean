import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window54786 : fastPackedCompare row word 54786 512 false = true ∧ fastPackedPositive row word 54786 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55298 : fastPackedCompare row word 55298 512 false = true ∧ fastPackedPositive row word 55298 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55810 : fastPackedCompare row word 55810 512 false = true ∧ fastPackedPositive row word 55810 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56322 : fastPackedCompare row word 56322 512 false = true ∧ fastPackedPositive row word 56322 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
