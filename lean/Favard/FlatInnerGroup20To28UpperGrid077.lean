import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window144896 : fastPackedCompare row word 144896 512 true = true ∧ fastPackedPositive row word 144896 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window145408 : fastPackedCompare row word 145408 512 true = true ∧ fastPackedPositive row word 145408 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window145920 : fastPackedCompare row word 145920 512 true = true ∧ fastPackedPositive row word 145920 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window146432 : fastPackedCompare row word 146432 512 true = true ∧ fastPackedPositive row word 146432 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
