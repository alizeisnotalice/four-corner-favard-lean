import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window244224 : fastPackedCompare row word 244224 512 false = true ∧ fastPackedPositive row word 244224 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window244736 : fastPackedCompare row word 244736 512 false = true ∧ fastPackedPositive row word 244736 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window245248 : fastPackedCompare row word 245248 512 false = true ∧ fastPackedPositive row word 245248 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window245760 : fastPackedCompare row word 245760 512 false = true ∧ fastPackedPositive row word 245760 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
