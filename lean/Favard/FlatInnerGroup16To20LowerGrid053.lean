import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window100869 : fastPackedCompare row word 100869 512 false = true ∧ fastPackedPositive row word 100869 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101381 : fastPackedCompare row word 101381 512 false = true ∧ fastPackedPositive row word 101381 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101893 : fastPackedCompare row word 101893 512 false = true ∧ fastPackedPositive row word 101893 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102405 : fastPackedCompare row word 102405 512 false = true ∧ fastPackedPositive row word 102405 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
