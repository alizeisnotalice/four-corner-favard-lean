import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window50184 : fastPackedCompare row word 50184 512 false = true ∧ fastPackedPositive row word 50184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50696 : fastPackedCompare row word 50696 512 false = true ∧ fastPackedPositive row word 50696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51208 : fastPackedCompare row word 51208 512 false = true ∧ fastPackedPositive row word 51208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51720 : fastPackedCompare row word 51720 512 false = true ∧ fastPackedPositive row word 51720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
