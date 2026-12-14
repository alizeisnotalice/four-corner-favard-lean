import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window221696 : fastPackedCompare row word 221696 512 false = true ∧ fastPackedPositive row word 221696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window222208 : fastPackedCompare row word 222208 512 false = true ∧ fastPackedPositive row word 222208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window222720 : fastPackedCompare row word 222720 512 false = true ∧ fastPackedPositive row word 222720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window223232 : fastPackedCompare row word 223232 512 false = true ∧ fastPackedPositive row word 223232 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
