import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window260608 : fastPackedCompare row word 260608 512 true = true ∧ fastPackedPositive row word 260608 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window261120 : fastPackedCompare row word 261120 512 true = true ∧ fastPackedPositive row word 261120 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window261632 : fastPackedCompare row word 261632 512 true = true ∧ fastPackedPositive row word 261632 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
