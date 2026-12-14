import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window129544 : fastPackedCompare row word 129544 512 false = true ∧ fastPackedPositive row word 129544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130056 : fastPackedCompare row word 130056 512 false = true ∧ fastPackedPositive row word 130056 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130568 : fastPackedCompare row word 130568 504 false = true ∧ fastPackedPositive row word 130568 504 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 false = true ∧ fastPackedPositive row word 131072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
