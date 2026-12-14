import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window23056 : fastPackedCompare row word 23056 512 true = true ∧ fastPackedPositive row word 23056 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23568 : fastPackedCompare row word 23568 512 true = true ∧ fastPackedPositive row word 23568 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24080 : fastPackedCompare row word 24080 512 true = true ∧ fastPackedPositive row word 24080 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24592 : fastPackedCompare row word 24592 512 true = true ∧ fastPackedPositive row word 24592 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
