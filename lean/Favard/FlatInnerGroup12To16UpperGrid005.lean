import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window8712 : fastPackedCompare row word 8712 512 true = true ∧ fastPackedPositive row word 8712 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9224 : fastPackedCompare row word 9224 512 true = true ∧ fastPackedPositive row word 9224 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9736 : fastPackedCompare row word 9736 512 true = true ∧ fastPackedPositive row word 9736 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10248 : fastPackedCompare row word 10248 512 true = true ∧ fastPackedPositive row word 10248 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
