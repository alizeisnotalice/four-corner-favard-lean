import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window168968 : fastPackedCompare row word 168968 512 false = true ∧ fastPackedPositive row word 168968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169480 : fastPackedCompare row word 169480 512 false = true ∧ fastPackedPositive row word 169480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169992 : fastPackedCompare row word 169992 512 false = true ∧ fastPackedPositive row word 169992 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window170504 : fastPackedCompare row word 170504 512 false = true ∧ fastPackedPositive row word 170504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
