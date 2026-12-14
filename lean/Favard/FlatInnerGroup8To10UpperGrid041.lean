import Favard.FlatInnerGroup8To10Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Upper
open FlatLanes

theorem window79365 : fastPackedCompare row word 79365 512 true = true ∧ fastPackedPositive row word 79365 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79877 : fastPackedCompare row word 79877 512 true = true ∧ fastPackedPositive row word 79877 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80389 : fastPackedCompare row word 80389 512 true = true ∧ fastPackedPositive row word 80389 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80901 : fastPackedCompare row word 80901 512 true = true ∧ fastPackedPositive row word 80901 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Upper
