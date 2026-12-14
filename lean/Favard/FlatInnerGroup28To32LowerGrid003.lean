import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window4624 : fastPackedCompare row word 4624 512 false = true ∧ fastPackedPositive row word 4624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5136 : fastPackedCompare row word 5136 512 false = true ∧ fastPackedPositive row word 5136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5648 : fastPackedCompare row word 5648 512 false = true ∧ fastPackedPositive row word 5648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6160 : fastPackedCompare row word 6160 512 false = true ∧ fastPackedPositive row word 6160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
