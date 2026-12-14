import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window164871 : fastPackedCompare row word 164871 512 true = true ∧ fastPackedPositive row word 164871 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165383 : fastPackedCompare row word 165383 512 true = true ∧ fastPackedPositive row word 165383 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165895 : fastPackedCompare row word 165895 512 true = true ∧ fastPackedPositive row word 165895 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166407 : fastPackedCompare row word 166407 512 true = true ∧ fastPackedPositive row word 166407 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
