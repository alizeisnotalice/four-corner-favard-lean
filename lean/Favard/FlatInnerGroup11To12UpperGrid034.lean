import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window65541 : fastPackedCompare row word 65541 1 true = true ∧ fastPackedPositive row word 65541 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65542 : fastPackedCompare row word 65542 512 true = true ∧ fastPackedPositive row word 65542 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66054 : fastPackedCompare row word 66054 512 true = true ∧ fastPackedPositive row word 66054 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66566 : fastPackedCompare row word 66566 512 true = true ∧ fastPackedPositive row word 66566 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
