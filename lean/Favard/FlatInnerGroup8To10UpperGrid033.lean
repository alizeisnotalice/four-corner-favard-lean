import Favard.FlatInnerGroup8To10Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Upper
open FlatLanes

theorem window65027 : fastPackedCompare row word 65027 504 true = true ∧ fastPackedPositive row word 65027 504 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65531 : fastPackedCompare row word 65531 1 true = true ∧ fastPackedPositive row word 65531 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65532 : fastPackedCompare row word 65532 4 true = true ∧ fastPackedPositive row word 65532 4 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 4 true = true ∧ fastPackedPositive row word 65536 4 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Upper
