import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window95750 : fastPackedCompare row word 95750 512 false = true ∧ fastPackedPositive row word 95750 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96262 : fastPackedCompare row word 96262 512 false = true ∧ fastPackedPositive row word 96262 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96774 : fastPackedCompare row word 96774 512 false = true ∧ fastPackedPositive row word 96774 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97286 : fastPackedCompare row word 97286 512 false = true ∧ fastPackedPositive row word 97286 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
