import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window177160 : fastPackedCompare row word 177160 512 false = true ∧ fastPackedPositive row word 177160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177672 : fastPackedCompare row word 177672 512 false = true ∧ fastPackedPositive row word 177672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178184 : fastPackedCompare row word 178184 512 false = true ∧ fastPackedPositive row word 178184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178696 : fastPackedCompare row word 178696 512 false = true ∧ fastPackedPositive row word 178696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
