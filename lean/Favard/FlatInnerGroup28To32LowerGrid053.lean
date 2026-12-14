import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window100872 : fastPackedCompare row word 100872 512 false = true ∧ fastPackedPositive row word 100872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101384 : fastPackedCompare row word 101384 512 false = true ∧ fastPackedPositive row word 101384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101896 : fastPackedCompare row word 101896 512 false = true ∧ fastPackedPositive row word 101896 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102408 : fastPackedCompare row word 102408 512 false = true ∧ fastPackedPositive row word 102408 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
