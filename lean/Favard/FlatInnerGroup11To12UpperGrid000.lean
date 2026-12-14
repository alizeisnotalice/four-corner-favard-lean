import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 5 true = true ∧ fastPackedPositive row word 0 5 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5 : fastPackedCompare row word 5 1 true = true ∧ fastPackedPositive row word 5 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6 : fastPackedCompare row word 6 512 true = true ∧ fastPackedPositive row word 6 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window518 : fastPackedCompare row word 518 512 true = true ∧ fastPackedPositive row word 518 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
