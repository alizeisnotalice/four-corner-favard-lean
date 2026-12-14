import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window238592 : fastPackedCompare row word 238592 512 false = true ∧ fastPackedPositive row word 238592 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239104 : fastPackedCompare row word 239104 512 false = true ∧ fastPackedPositive row word 239104 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239616 : fastPackedCompare row word 239616 512 false = true ∧ fastPackedPositive row word 239616 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window240128 : fastPackedCompare row word 240128 512 false = true ∧ fastPackedPositive row word 240128 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
