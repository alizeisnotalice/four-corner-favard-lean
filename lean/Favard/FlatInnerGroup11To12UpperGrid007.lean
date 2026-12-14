import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window13318 : fastPackedCompare row word 13318 512 true = true ∧ fastPackedPositive row word 13318 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13830 : fastPackedCompare row word 13830 512 true = true ∧ fastPackedPositive row word 13830 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14342 : fastPackedCompare row word 14342 512 true = true ∧ fastPackedPositive row word 14342 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14854 : fastPackedCompare row word 14854 512 true = true ∧ fastPackedPositive row word 14854 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
