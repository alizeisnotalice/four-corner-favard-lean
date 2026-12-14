import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window65522 : fastPackedCompare row word 65522 14 false = true ∧ fastPackedPositive row word 65522 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 14 false = true ∧ fastPackedPositive row word 65536 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65550 : fastPackedCompare row word 65550 1 false = true ∧ fastPackedPositive row word 65550 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65551 : fastPackedCompare row word 65551 1 false = true ∧ fastPackedPositive row word 65551 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
