import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window114690 : fastPackedCompare row word 114690 512 true = true ∧ fastPackedPositive row word 114690 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115202 : fastPackedCompare row word 115202 512 true = true ∧ fastPackedPositive row word 115202 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115714 : fastPackedCompare row word 115714 512 true = true ∧ fastPackedPositive row word 115714 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116226 : fastPackedCompare row word 116226 512 true = true ∧ fastPackedPositive row word 116226 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
