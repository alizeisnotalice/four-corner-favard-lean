import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window115208 : fastPackedCompare row word 115208 512 true = true ∧ fastPackedPositive row word 115208 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115720 : fastPackedCompare row word 115720 512 true = true ∧ fastPackedPositive row word 115720 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116232 : fastPackedCompare row word 116232 512 true = true ∧ fastPackedPositive row word 116232 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116744 : fastPackedCompare row word 116744 512 true = true ∧ fastPackedPositive row word 116744 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
