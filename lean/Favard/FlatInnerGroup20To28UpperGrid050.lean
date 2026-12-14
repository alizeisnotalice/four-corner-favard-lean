import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window92174 : fastPackedCompare row word 92174 512 true = true ∧ fastPackedPositive row word 92174 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92686 : fastPackedCompare row word 92686 512 true = true ∧ fastPackedPositive row word 92686 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93198 : fastPackedCompare row word 93198 512 true = true ∧ fastPackedPositive row word 93198 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93710 : fastPackedCompare row word 93710 512 true = true ∧ fastPackedPositive row word 93710 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
