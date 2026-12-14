import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window173064 : fastPackedCompare row word 173064 512 true = true ∧ fastPackedPositive row word 173064 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window173576 : fastPackedCompare row word 173576 512 true = true ∧ fastPackedPositive row word 173576 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174088 : fastPackedCompare row word 174088 512 true = true ∧ fastPackedPositive row word 174088 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window174600 : fastPackedCompare row word 174600 512 true = true ∧ fastPackedPositive row word 174600 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
