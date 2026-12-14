import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window22030 : fastPackedCompare row word 22030 512 true = true ∧ fastPackedPositive row word 22030 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22542 : fastPackedCompare row word 22542 512 true = true ∧ fastPackedPositive row word 22542 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23054 : fastPackedCompare row word 23054 512 true = true ∧ fastPackedPositive row word 23054 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23566 : fastPackedCompare row word 23566 512 true = true ∧ fastPackedPositive row word 23566 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
