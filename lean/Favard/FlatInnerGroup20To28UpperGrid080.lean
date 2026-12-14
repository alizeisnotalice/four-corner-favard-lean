import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window151040 : fastPackedCompare row word 151040 512 true = true ∧ fastPackedPositive row word 151040 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window151552 : fastPackedCompare row word 151552 512 true = true ∧ fastPackedPositive row word 151552 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152064 : fastPackedCompare row word 152064 512 true = true ∧ fastPackedPositive row word 152064 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152576 : fastPackedCompare row word 152576 512 true = true ∧ fastPackedPositive row word 152576 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
