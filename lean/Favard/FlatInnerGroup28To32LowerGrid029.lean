import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window56328 : fastPackedCompare row word 56328 512 false = true ∧ fastPackedPositive row word 56328 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56840 : fastPackedCompare row word 56840 512 false = true ∧ fastPackedPositive row word 56840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57352 : fastPackedCompare row word 57352 512 false = true ∧ fastPackedPositive row word 57352 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57864 : fastPackedCompare row word 57864 512 false = true ∧ fastPackedPositive row word 57864 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
