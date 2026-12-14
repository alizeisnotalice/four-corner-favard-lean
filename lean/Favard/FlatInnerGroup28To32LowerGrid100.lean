import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window195592 : fastPackedCompare row word 195592 512 false = true ∧ fastPackedPositive row word 195592 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196104 : fastPackedCompare row word 196104 504 false = true ∧ fastPackedPositive row word 196104 504 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window197120 : fastPackedCompare row word 197120 512 false = true ∧ fastPackedPositive row word 197120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
