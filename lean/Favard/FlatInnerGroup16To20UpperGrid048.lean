import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window92170 : fastPackedCompare row word 92170 512 true = true ∧ fastPackedPositive row word 92170 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92682 : fastPackedCompare row word 92682 512 true = true ∧ fastPackedPositive row word 92682 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93194 : fastPackedCompare row word 93194 512 true = true ∧ fastPackedPositive row word 93194 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93706 : fastPackedCompare row word 93706 512 true = true ∧ fastPackedPositive row word 93706 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
