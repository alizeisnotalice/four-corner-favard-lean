import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window128519 : fastPackedCompare row word 128519 512 true = true ∧ fastPackedPositive row word 128519 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129031 : fastPackedCompare row word 129031 512 true = true ∧ fastPackedPositive row word 129031 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129543 : fastPackedCompare row word 129543 512 true = true ∧ fastPackedPositive row word 129543 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130055 : fastPackedCompare row word 130055 512 true = true ∧ fastPackedPositive row word 130055 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
