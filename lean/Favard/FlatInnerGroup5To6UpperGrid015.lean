import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window29699 : fastPackedCompare row word 29699 512 true = true ∧ fastPackedPositive row word 29699 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30211 : fastPackedCompare row word 30211 512 true = true ∧ fastPackedPositive row word 30211 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30723 : fastPackedCompare row word 30723 512 true = true ∧ fastPackedPositive row word 30723 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31235 : fastPackedCompare row word 31235 512 true = true ∧ fastPackedPositive row word 31235 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
