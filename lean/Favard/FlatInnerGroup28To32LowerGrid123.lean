import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window242688 : fastPackedCompare row word 242688 512 false = true ∧ fastPackedPositive row word 242688 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window243200 : fastPackedCompare row word 243200 512 false = true ∧ fastPackedPositive row word 243200 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window243712 : fastPackedCompare row word 243712 512 false = true ∧ fastPackedPositive row word 243712 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window244224 : fastPackedCompare row word 244224 512 false = true ∧ fastPackedPositive row word 244224 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
