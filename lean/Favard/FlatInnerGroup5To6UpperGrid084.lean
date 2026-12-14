import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window164354 : fastPackedCompare row word 164354 512 true = true ∧ fastPackedPositive row word 164354 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164866 : fastPackedCompare row word 164866 512 true = true ∧ fastPackedPositive row word 164866 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165378 : fastPackedCompare row word 165378 512 true = true ∧ fastPackedPositive row word 165378 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165890 : fastPackedCompare row word 165890 512 true = true ∧ fastPackedPositive row word 165890 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
