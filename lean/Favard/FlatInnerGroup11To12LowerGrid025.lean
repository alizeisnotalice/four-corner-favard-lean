import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window48643 : fastPackedCompare row word 48643 512 false = true ∧ fastPackedPositive row word 48643 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49155 : fastPackedCompare row word 49155 512 false = true ∧ fastPackedPositive row word 49155 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49667 : fastPackedCompare row word 49667 512 false = true ∧ fastPackedPositive row word 49667 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50179 : fastPackedCompare row word 50179 512 false = true ∧ fastPackedPositive row word 50179 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
