import Favard.FlatInnerGroup8To10Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Upper
open FlatLanes

theorem window11269 : fastPackedCompare row word 11269 512 true = true ∧ fastPackedPositive row word 11269 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11781 : fastPackedCompare row word 11781 512 true = true ∧ fastPackedPositive row word 11781 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12293 : fastPackedCompare row word 12293 512 true = true ∧ fastPackedPositive row word 12293 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12805 : fastPackedCompare row word 12805 512 true = true ∧ fastPackedPositive row word 12805 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Upper
