import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window109064 : fastPackedCompare row word 109064 512 true = true ∧ fastPackedPositive row word 109064 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109576 : fastPackedCompare row word 109576 512 true = true ∧ fastPackedPositive row word 109576 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110088 : fastPackedCompare row word 110088 512 true = true ∧ fastPackedPositive row word 110088 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110600 : fastPackedCompare row word 110600 512 true = true ∧ fastPackedPositive row word 110600 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
