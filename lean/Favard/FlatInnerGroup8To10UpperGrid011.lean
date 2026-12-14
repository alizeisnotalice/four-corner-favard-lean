import Favard.FlatInnerGroup8To10Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Upper
open FlatLanes

theorem window21509 : fastPackedCompare row word 21509 512 true = true ∧ fastPackedPositive row word 21509 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22021 : fastPackedCompare row word 22021 512 true = true ∧ fastPackedPositive row word 22021 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22533 : fastPackedCompare row word 22533 512 true = true ∧ fastPackedPositive row word 22533 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23045 : fastPackedCompare row word 23045 512 true = true ∧ fastPackedPositive row word 23045 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Upper
