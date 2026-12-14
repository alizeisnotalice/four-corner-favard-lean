import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window219648 : fastPackedCompare row word 219648 512 false = true ∧ fastPackedPositive row word 219648 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window220160 : fastPackedCompare row word 220160 512 false = true ∧ fastPackedPositive row word 220160 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window220672 : fastPackedCompare row word 220672 512 false = true ∧ fastPackedPositive row word 220672 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window221184 : fastPackedCompare row word 221184 512 false = true ∧ fastPackedPositive row word 221184 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
