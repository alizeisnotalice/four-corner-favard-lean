import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window217600 : fastPackedCompare row word 217600 512 true = true ∧ fastPackedPositive row word 217600 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218112 : fastPackedCompare row word 218112 512 true = true ∧ fastPackedPositive row word 218112 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218624 : fastPackedCompare row word 218624 512 true = true ∧ fastPackedPositive row word 218624 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219136 : fastPackedCompare row word 219136 512 true = true ∧ fastPackedPositive row word 219136 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
