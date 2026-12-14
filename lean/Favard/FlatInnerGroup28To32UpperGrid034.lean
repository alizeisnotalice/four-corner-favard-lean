import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window65522 : fastPackedCompare row word 65522 14 true = true ∧ fastPackedPositive row word 65522 14 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 14 true = true ∧ fastPackedPositive row word 65536 14 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65550 : fastPackedCompare row word 65550 1 true = true ∧ fastPackedPositive row word 65550 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65551 : fastPackedCompare row word 65551 1 true = true ∧ fastPackedPositive row word 65551 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
