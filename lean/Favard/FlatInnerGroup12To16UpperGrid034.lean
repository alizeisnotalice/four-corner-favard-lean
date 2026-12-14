import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window65530 : fastPackedCompare row word 65530 6 true = true ∧ fastPackedPositive row word 65530 6 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 6 true = true ∧ fastPackedPositive row word 65536 6 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65542 : fastPackedCompare row word 65542 1 true = true ∧ fastPackedPositive row word 65542 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65543 : fastPackedCompare row word 65543 1 true = true ∧ fastPackedPositive row word 65543 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
