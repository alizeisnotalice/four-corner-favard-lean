import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window98297 : fastPackedCompare row word 98297 1 true = true ∧ fastPackedPositive row word 98297 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98298 : fastPackedCompare row word 98298 1 true = true ∧ fastPackedPositive row word 98298 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98299 : fastPackedCompare row word 98299 10 true = true ∧ fastPackedPositive row word 98299 10 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98309 : fastPackedCompare row word 98309 1 true = true ∧ fastPackedPositive row word 98309 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
