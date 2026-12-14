import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window77840 : fastPackedCompare row word 77840 512 false = true ∧ fastPackedPositive row word 77840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window78352 : fastPackedCompare row word 78352 512 false = true ∧ fastPackedPositive row word 78352 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window78864 : fastPackedCompare row word 78864 512 false = true ∧ fastPackedPositive row word 78864 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79376 : fastPackedCompare row word 79376 512 false = true ∧ fastPackedPositive row word 79376 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
