import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window32769 : fastPackedCompare row word 32769 1 true = true ∧ fastPackedPositive row word 32769 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32770 : fastPackedCompare row word 32770 512 true = true ∧ fastPackedPositive row word 32770 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33282 : fastPackedCompare row word 33282 512 true = true ∧ fastPackedPositive row word 33282 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33794 : fastPackedCompare row word 33794 512 true = true ∧ fastPackedPositive row word 33794 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
