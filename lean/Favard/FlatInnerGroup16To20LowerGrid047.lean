import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window90122 : fastPackedCompare row word 90122 512 false = true ∧ fastPackedPositive row word 90122 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90634 : fastPackedCompare row word 90634 512 false = true ∧ fastPackedPositive row word 90634 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91146 : fastPackedCompare row word 91146 512 false = true ∧ fastPackedPositive row word 91146 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91658 : fastPackedCompare row word 91658 512 false = true ∧ fastPackedPositive row word 91658 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
