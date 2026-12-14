import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window104968 : fastPackedCompare row word 104968 512 false = true ∧ fastPackedPositive row word 104968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105480 : fastPackedCompare row word 105480 512 false = true ∧ fastPackedPositive row word 105480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105992 : fastPackedCompare row word 105992 512 false = true ∧ fastPackedPositive row word 105992 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106504 : fastPackedCompare row word 106504 512 false = true ∧ fastPackedPositive row word 106504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
