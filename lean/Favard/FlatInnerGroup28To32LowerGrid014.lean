import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window27152 : fastPackedCompare row word 27152 512 false = true ∧ fastPackedPositive row word 27152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27664 : fastPackedCompare row word 27664 512 false = true ∧ fastPackedPositive row word 27664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28176 : fastPackedCompare row word 28176 512 false = true ∧ fastPackedPositive row word 28176 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28688 : fastPackedCompare row word 28688 512 false = true ∧ fastPackedPositive row word 28688 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
