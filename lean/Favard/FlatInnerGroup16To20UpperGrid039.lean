import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window73738 : fastPackedCompare row word 73738 512 true = true ∧ fastPackedPositive row word 73738 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74250 : fastPackedCompare row word 74250 512 true = true ∧ fastPackedPositive row word 74250 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74762 : fastPackedCompare row word 74762 512 true = true ∧ fastPackedPositive row word 74762 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75274 : fastPackedCompare row word 75274 512 true = true ∧ fastPackedPositive row word 75274 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
