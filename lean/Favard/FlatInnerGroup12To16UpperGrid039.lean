import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window73736 : fastPackedCompare row word 73736 512 true = true ∧ fastPackedPositive row word 73736 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74248 : fastPackedCompare row word 74248 512 true = true ∧ fastPackedPositive row word 74248 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74760 : fastPackedCompare row word 74760 512 true = true ∧ fastPackedPositive row word 74760 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75272 : fastPackedCompare row word 75272 512 true = true ∧ fastPackedPositive row word 75272 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
