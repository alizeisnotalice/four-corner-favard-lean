import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window32761 : fastPackedCompare row word 32761 14 true = true ∧ fastPackedPositive row word 32761 14 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32775 : fastPackedCompare row word 32775 1 true = true ∧ fastPackedPositive row word 32775 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32776 : fastPackedCompare row word 32776 512 true = true ∧ fastPackedPositive row word 32776 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33288 : fastPackedCompare row word 33288 512 true = true ∧ fastPackedPositive row word 33288 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
