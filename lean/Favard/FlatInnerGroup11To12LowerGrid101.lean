import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window199168 : fastPackedCompare row word 199168 512 false = true ∧ fastPackedPositive row word 199168 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window199680 : fastPackedCompare row word 199680 512 false = true ∧ fastPackedPositive row word 199680 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window200192 : fastPackedCompare row word 200192 512 false = true ∧ fastPackedPositive row word 200192 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window200704 : fastPackedCompare row word 200704 512 false = true ∧ fastPackedPositive row word 200704 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
