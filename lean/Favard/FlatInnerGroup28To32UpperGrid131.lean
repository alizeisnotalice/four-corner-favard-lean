import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window259072 : fastPackedCompare row word 259072 512 true = true ∧ fastPackedPositive row word 259072 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window259584 : fastPackedCompare row word 259584 512 true = true ∧ fastPackedPositive row word 259584 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window260096 : fastPackedCompare row word 260096 512 true = true ∧ fastPackedPositive row word 260096 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window260608 : fastPackedCompare row word 260608 512 true = true ∧ fastPackedPositive row word 260608 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
