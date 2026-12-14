import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window218112 : fastPackedCompare row word 218112 512 false = true ∧ fastPackedPositive row word 218112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218624 : fastPackedCompare row word 218624 512 false = true ∧ fastPackedPositive row word 218624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219136 : fastPackedCompare row word 219136 512 false = true ∧ fastPackedPositive row word 219136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219648 : fastPackedCompare row word 219648 512 false = true ∧ fastPackedPositive row word 219648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
