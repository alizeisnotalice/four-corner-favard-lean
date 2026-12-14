import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window209920 : fastPackedCompare row word 209920 512 false = true ∧ fastPackedPositive row word 209920 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window210432 : fastPackedCompare row word 210432 512 false = true ∧ fastPackedPositive row word 210432 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window210944 : fastPackedCompare row word 210944 512 false = true ∧ fastPackedPositive row word 210944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window211456 : fastPackedCompare row word 211456 512 false = true ∧ fastPackedPositive row word 211456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
