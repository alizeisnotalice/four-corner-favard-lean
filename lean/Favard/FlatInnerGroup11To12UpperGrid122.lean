import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window242176 : fastPackedCompare row word 242176 512 true = true ∧ fastPackedPositive row word 242176 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window242688 : fastPackedCompare row word 242688 512 true = true ∧ fastPackedPositive row word 242688 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window243200 : fastPackedCompare row word 243200 512 true = true ∧ fastPackedPositive row word 243200 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window243712 : fastPackedCompare row word 243712 512 true = true ∧ fastPackedPositive row word 243712 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
