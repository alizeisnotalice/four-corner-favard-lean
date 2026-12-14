import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window193544 : fastPackedCompare row word 193544 512 true = true ∧ fastPackedPositive row word 193544 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194056 : fastPackedCompare row word 194056 512 true = true ∧ fastPackedPositive row word 194056 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194568 : fastPackedCompare row word 194568 512 true = true ∧ fastPackedPositive row word 194568 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195080 : fastPackedCompare row word 195080 512 true = true ∧ fastPackedPositive row word 195080 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
