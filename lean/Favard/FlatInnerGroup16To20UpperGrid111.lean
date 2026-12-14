import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window218112 : fastPackedCompare row word 218112 512 true = true ∧ fastPackedPositive row word 218112 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218624 : fastPackedCompare row word 218624 512 true = true ∧ fastPackedPositive row word 218624 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219136 : fastPackedCompare row word 219136 512 true = true ∧ fastPackedPositive row word 219136 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219648 : fastPackedCompare row word 219648 512 true = true ∧ fastPackedPositive row word 219648 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
