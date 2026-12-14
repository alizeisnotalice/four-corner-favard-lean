import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window6672 : fastPackedCompare row word 6672 512 false = true ∧ fastPackedPositive row word 6672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7184 : fastPackedCompare row word 7184 512 false = true ∧ fastPackedPositive row word 7184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7696 : fastPackedCompare row word 7696 512 false = true ∧ fastPackedPositive row word 7696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8208 : fastPackedCompare row word 8208 512 false = true ∧ fastPackedPositive row word 8208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
