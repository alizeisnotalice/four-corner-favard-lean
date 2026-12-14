import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window7694 : fastPackedCompare row word 7694 512 true = true ∧ fastPackedPositive row word 7694 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8206 : fastPackedCompare row word 8206 512 true = true ∧ fastPackedPositive row word 8206 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8718 : fastPackedCompare row word 8718 512 true = true ∧ fastPackedPositive row word 8718 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9230 : fastPackedCompare row word 9230 512 true = true ∧ fastPackedPositive row word 9230 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
