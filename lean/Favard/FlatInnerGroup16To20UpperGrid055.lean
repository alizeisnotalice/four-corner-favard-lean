import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window104965 : fastPackedCompare row word 104965 512 true = true ∧ fastPackedPositive row word 104965 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105477 : fastPackedCompare row word 105477 512 true = true ∧ fastPackedPositive row word 105477 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105989 : fastPackedCompare row word 105989 512 true = true ∧ fastPackedPositive row word 105989 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106501 : fastPackedCompare row word 106501 512 true = true ∧ fastPackedPositive row word 106501 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
