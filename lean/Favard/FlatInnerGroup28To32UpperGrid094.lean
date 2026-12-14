import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window183304 : fastPackedCompare row word 183304 512 true = true ∧ fastPackedPositive row word 183304 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183816 : fastPackedCompare row word 183816 512 true = true ∧ fastPackedPositive row word 183816 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184328 : fastPackedCompare row word 184328 512 true = true ∧ fastPackedPositive row word 184328 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184840 : fastPackedCompare row word 184840 512 true = true ∧ fastPackedPositive row word 184840 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
