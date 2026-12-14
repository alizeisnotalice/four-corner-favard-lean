import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window27652 : fastPackedCompare row word 27652 512 true = true ∧ fastPackedPositive row word 27652 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28164 : fastPackedCompare row word 28164 512 true = true ∧ fastPackedPositive row word 28164 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28676 : fastPackedCompare row word 28676 512 true = true ∧ fastPackedPositive row word 28676 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29188 : fastPackedCompare row word 29188 512 true = true ∧ fastPackedPositive row word 29188 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
