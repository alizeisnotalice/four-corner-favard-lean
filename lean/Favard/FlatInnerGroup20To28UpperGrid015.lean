import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window28174 : fastPackedCompare row word 28174 512 true = true ∧ fastPackedPositive row word 28174 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28686 : fastPackedCompare row word 28686 512 true = true ∧ fastPackedPositive row word 28686 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29198 : fastPackedCompare row word 29198 512 true = true ∧ fastPackedPositive row word 29198 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29710 : fastPackedCompare row word 29710 512 true = true ∧ fastPackedPositive row word 29710 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
