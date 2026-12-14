import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window195075 : fastPackedCompare row word 195075 512 false = true ∧ fastPackedPositive row word 195075 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195587 : fastPackedCompare row word 195587 512 false = true ∧ fastPackedPositive row word 195587 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196099 : fastPackedCompare row word 196099 509 false = true ∧ fastPackedPositive row word 196099 509 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
