import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window48136 : fastPackedCompare row word 48136 512 false = true ∧ fastPackedPositive row word 48136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48648 : fastPackedCompare row word 48648 512 false = true ∧ fastPackedPositive row word 48648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49160 : fastPackedCompare row word 49160 512 false = true ∧ fastPackedPositive row word 49160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49672 : fastPackedCompare row word 49672 512 false = true ∧ fastPackedPositive row word 49672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
