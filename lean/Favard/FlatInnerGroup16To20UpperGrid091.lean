import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window177157 : fastPackedCompare row word 177157 512 true = true ∧ fastPackedPositive row word 177157 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177669 : fastPackedCompare row word 177669 512 true = true ∧ fastPackedPositive row word 177669 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178181 : fastPackedCompare row word 178181 512 true = true ∧ fastPackedPositive row word 178181 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178693 : fastPackedCompare row word 178693 512 true = true ∧ fastPackedPositive row word 178693 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
