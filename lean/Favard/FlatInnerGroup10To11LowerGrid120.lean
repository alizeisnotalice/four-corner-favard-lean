import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window238080 : fastPackedCompare row word 238080 512 false = true ∧ fastPackedPositive row word 238080 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window238592 : fastPackedCompare row word 238592 512 false = true ∧ fastPackedPositive row word 238592 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239104 : fastPackedCompare row word 239104 512 false = true ∧ fastPackedPositive row word 239104 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window239616 : fastPackedCompare row word 239616 512 false = true ∧ fastPackedPositive row word 239616 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
