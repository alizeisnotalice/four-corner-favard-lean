import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window135680 : fastPackedCompare row word 135680 512 true = true ∧ fastPackedPositive row word 135680 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136192 : fastPackedCompare row word 136192 512 true = true ∧ fastPackedPositive row word 136192 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136704 : fastPackedCompare row word 136704 512 true = true ∧ fastPackedPositive row word 136704 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137216 : fastPackedCompare row word 137216 512 true = true ∧ fastPackedPositive row word 137216 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
