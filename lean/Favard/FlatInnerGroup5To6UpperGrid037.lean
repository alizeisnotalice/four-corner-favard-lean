import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window71171 : fastPackedCompare row word 71171 512 true = true ∧ fastPackedPositive row word 71171 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71683 : fastPackedCompare row word 71683 512 true = true ∧ fastPackedPositive row word 71683 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72195 : fastPackedCompare row word 72195 512 true = true ∧ fastPackedPositive row word 72195 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72707 : fastPackedCompare row word 72707 512 true = true ∧ fastPackedPositive row word 72707 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
