import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window67600 : fastPackedCompare row word 67600 512 false = true ∧ fastPackedPositive row word 67600 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68112 : fastPackedCompare row word 68112 512 false = true ∧ fastPackedPositive row word 68112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68624 : fastPackedCompare row word 68624 512 false = true ∧ fastPackedPositive row word 68624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69136 : fastPackedCompare row word 69136 512 false = true ∧ fastPackedPositive row word 69136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
