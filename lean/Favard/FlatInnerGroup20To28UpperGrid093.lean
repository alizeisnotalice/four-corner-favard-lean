import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window175111 : fastPackedCompare row word 175111 512 true = true ∧ fastPackedPositive row word 175111 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175623 : fastPackedCompare row word 175623 512 true = true ∧ fastPackedPositive row word 175623 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176135 : fastPackedCompare row word 176135 512 true = true ∧ fastPackedPositive row word 176135 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176647 : fastPackedCompare row word 176647 512 true = true ∧ fastPackedPositive row word 176647 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
