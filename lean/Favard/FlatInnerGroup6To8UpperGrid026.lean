import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window50690 : fastPackedCompare row word 50690 512 true = true ∧ fastPackedPositive row word 50690 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51202 : fastPackedCompare row word 51202 512 true = true ∧ fastPackedPositive row word 51202 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51714 : fastPackedCompare row word 51714 512 true = true ∧ fastPackedPositive row word 51714 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52226 : fastPackedCompare row word 52226 512 true = true ∧ fastPackedPositive row word 52226 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
