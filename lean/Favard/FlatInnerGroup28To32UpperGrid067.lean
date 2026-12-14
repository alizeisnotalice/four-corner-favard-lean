import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window129544 : fastPackedCompare row word 129544 512 true = true ∧ fastPackedPositive row word 129544 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130056 : fastPackedCompare row word 130056 512 true = true ∧ fastPackedPositive row word 130056 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130568 : fastPackedCompare row word 130568 504 true = true ∧ fastPackedPositive row word 130568 504 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 true = true ∧ fastPackedPositive row word 131072 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
