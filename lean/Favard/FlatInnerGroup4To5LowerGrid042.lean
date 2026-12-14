import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window81411 : fastPackedCompare row word 81411 512 false = true ∧ fastPackedPositive row word 81411 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81923 : fastPackedCompare row word 81923 512 false = true ∧ fastPackedPositive row word 81923 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82435 : fastPackedCompare row word 82435 512 false = true ∧ fastPackedPositive row word 82435 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82947 : fastPackedCompare row word 82947 512 false = true ∧ fastPackedPositive row word 82947 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
