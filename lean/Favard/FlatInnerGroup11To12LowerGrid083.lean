import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window163837 : fastPackedCompare row word 163837 1 false = true ∧ fastPackedPositive row word 163837 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163838 : fastPackedCompare row word 163838 4 false = true ∧ fastPackedPositive row word 163838 4 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163842 : fastPackedCompare row word 163842 1 false = true ∧ fastPackedPositive row word 163842 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163843 : fastPackedCompare row word 163843 512 false = true ∧ fastPackedPositive row word 163843 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
