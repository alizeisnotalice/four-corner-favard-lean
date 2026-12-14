import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window164869 : fastPackedCompare row word 164869 512 false = true ∧ fastPackedPositive row word 164869 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165381 : fastPackedCompare row word 165381 512 false = true ∧ fastPackedPositive row word 165381 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165893 : fastPackedCompare row word 165893 512 false = true ∧ fastPackedPositive row word 165893 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166405 : fastPackedCompare row word 166405 512 false = true ∧ fastPackedPositive row word 166405 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
