import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window158208 : fastPackedCompare row word 158208 512 false = true ∧ fastPackedPositive row word 158208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window158720 : fastPackedCompare row word 158720 512 false = true ∧ fastPackedPositive row word 158720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window159232 : fastPackedCompare row word 159232 512 false = true ∧ fastPackedPositive row word 159232 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window159744 : fastPackedCompare row word 159744 512 false = true ∧ fastPackedPositive row word 159744 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
