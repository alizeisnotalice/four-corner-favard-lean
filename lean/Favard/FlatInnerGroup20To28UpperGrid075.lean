import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window140800 : fastPackedCompare row word 140800 512 true = true ∧ fastPackedPositive row word 140800 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window141312 : fastPackedCompare row word 141312 512 true = true ∧ fastPackedPositive row word 141312 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window141824 : fastPackedCompare row word 141824 512 true = true ∧ fastPackedPositive row word 141824 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window142336 : fastPackedCompare row word 142336 512 true = true ∧ fastPackedPositive row word 142336 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
