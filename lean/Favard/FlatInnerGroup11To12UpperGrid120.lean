import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window238080 : fastPackedCompare row word 238080 512 true = true ∧ fastPackedPositive row word 238080 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window238592 : fastPackedCompare row word 238592 512 true = true ∧ fastPackedPositive row word 238592 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239104 : fastPackedCompare row word 239104 512 true = true ∧ fastPackedPositive row word 239104 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239616 : fastPackedCompare row word 239616 512 true = true ∧ fastPackedPositive row word 239616 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
