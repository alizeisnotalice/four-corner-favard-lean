import Favard.FlatInnerGroup5To6Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Upper
open FlatLanes

theorem window104450 : fastPackedCompare row word 104450 512 true = true ∧ fastPackedPositive row word 104450 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104962 : fastPackedCompare row word 104962 512 true = true ∧ fastPackedPositive row word 104962 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105474 : fastPackedCompare row word 105474 512 true = true ∧ fastPackedPositive row word 105474 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105986 : fastPackedCompare row word 105986 512 true = true ∧ fastPackedPositive row word 105986 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Upper
