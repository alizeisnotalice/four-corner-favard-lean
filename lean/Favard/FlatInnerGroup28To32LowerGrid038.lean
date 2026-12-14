import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window71696 : fastPackedCompare row word 71696 512 false = true ∧ fastPackedPositive row word 71696 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72208 : fastPackedCompare row word 72208 512 false = true ∧ fastPackedPositive row word 72208 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72720 : fastPackedCompare row word 72720 512 false = true ∧ fastPackedPositive row word 72720 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73232 : fastPackedCompare row word 73232 512 false = true ∧ fastPackedPositive row word 73232 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
