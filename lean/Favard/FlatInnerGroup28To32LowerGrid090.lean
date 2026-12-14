import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window175112 : fastPackedCompare row word 175112 512 false = true ∧ fastPackedPositive row word 175112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175624 : fastPackedCompare row word 175624 512 false = true ∧ fastPackedPositive row word 175624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176136 : fastPackedCompare row word 176136 512 false = true ∧ fastPackedPositive row word 176136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176648 : fastPackedCompare row word 176648 512 false = true ∧ fastPackedPositive row word 176648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
