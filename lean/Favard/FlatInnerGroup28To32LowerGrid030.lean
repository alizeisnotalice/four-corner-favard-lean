import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window58376 : fastPackedCompare row word 58376 512 false = true ∧ fastPackedPositive row word 58376 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58888 : fastPackedCompare row word 58888 512 false = true ∧ fastPackedPositive row word 58888 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59400 : fastPackedCompare row word 59400 512 false = true ∧ fastPackedPositive row word 59400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59912 : fastPackedCompare row word 59912 512 false = true ∧ fastPackedPositive row word 59912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
