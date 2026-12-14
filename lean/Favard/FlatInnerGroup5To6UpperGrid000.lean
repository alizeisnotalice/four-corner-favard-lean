import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window0 : fastPackedCompare row word 0 2 true = true ∧ fastPackedPositive row word 0 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2 : fastPackedCompare row word 2 1 true = true ∧ fastPackedPositive row word 2 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3 : fastPackedCompare row word 3 512 true = true ∧ fastPackedPositive row word 3 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window515 : fastPackedCompare row word 515 512 true = true ∧ fastPackedPositive row word 515 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
