import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window89604 : fastPackedCompare row word 89604 512 true = true ∧ fastPackedPositive row word 89604 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90116 : fastPackedCompare row word 90116 512 true = true ∧ fastPackedPositive row word 90116 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90628 : fastPackedCompare row word 90628 512 true = true ∧ fastPackedPositive row word 90628 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91140 : fastPackedCompare row word 91140 512 true = true ∧ fastPackedPositive row word 91140 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
