import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window39944 : fastPackedCompare row word 39944 512 false = true ∧ fastPackedPositive row word 39944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40456 : fastPackedCompare row word 40456 512 false = true ∧ fastPackedPositive row word 40456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40968 : fastPackedCompare row word 40968 512 false = true ∧ fastPackedPositive row word 40968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41480 : fastPackedCompare row word 41480 512 false = true ∧ fastPackedPositive row word 41480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
