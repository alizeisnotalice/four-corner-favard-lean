import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window32761 : fastPackedCompare row word 32761 14 false = true ∧ fastPackedPositive row word 32761 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32775 : fastPackedCompare row word 32775 1 false = true ∧ fastPackedPositive row word 32775 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32776 : fastPackedCompare row word 32776 512 false = true ∧ fastPackedPositive row word 32776 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33288 : fastPackedCompare row word 33288 512 false = true ∧ fastPackedPositive row word 33288 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
