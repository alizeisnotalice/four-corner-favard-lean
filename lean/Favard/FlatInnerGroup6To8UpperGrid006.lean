import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window11268 : fastPackedCompare row word 11268 512 true = true ∧ fastPackedPositive row word 11268 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11780 : fastPackedCompare row word 11780 512 true = true ∧ fastPackedPositive row word 11780 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12292 : fastPackedCompare row word 12292 512 true = true ∧ fastPackedPositive row word 12292 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12804 : fastPackedCompare row word 12804 512 true = true ∧ fastPackedPositive row word 12804 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
