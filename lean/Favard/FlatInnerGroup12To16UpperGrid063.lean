import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window121348 : fastPackedCompare row word 121348 512 true = true ∧ fastPackedPositive row word 121348 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121860 : fastPackedCompare row word 121860 512 true = true ∧ fastPackedPositive row word 121860 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122372 : fastPackedCompare row word 122372 512 true = true ∧ fastPackedPositive row word 122372 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122884 : fastPackedCompare row word 122884 512 true = true ∧ fastPackedPositive row word 122884 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
