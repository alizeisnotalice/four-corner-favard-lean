import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window163837 : fastPackedCompare row word 163837 1 true = true ∧ fastPackedPositive row word 163837 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163838 : fastPackedCompare row word 163838 4 true = true ∧ fastPackedPositive row word 163838 4 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163842 : fastPackedCompare row word 163842 1 true = true ∧ fastPackedPositive row word 163842 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163843 : fastPackedCompare row word 163843 512 true = true ∧ fastPackedPositive row word 163843 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
