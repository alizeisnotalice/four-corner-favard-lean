import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window64520 : fastPackedCompare row word 64520 512 false = true ∧ fastPackedPositive row word 64520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65032 : fastPackedCompare row word 65032 488 false = true ∧ fastPackedPositive row word 65032 488 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65520 : fastPackedCompare row word 65520 1 false = true ∧ fastPackedPositive row word 65520 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65521 : fastPackedCompare row word 65521 1 false = true ∧ fastPackedPositive row word 65521 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
