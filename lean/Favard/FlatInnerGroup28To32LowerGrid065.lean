import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window125448 : fastPackedCompare row word 125448 512 false = true ∧ fastPackedPositive row word 125448 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125960 : fastPackedCompare row word 125960 512 false = true ∧ fastPackedPositive row word 125960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126472 : fastPackedCompare row word 126472 512 false = true ∧ fastPackedPositive row word 126472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126984 : fastPackedCompare row word 126984 512 false = true ∧ fastPackedPositive row word 126984 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
