import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window164872 : fastPackedCompare row word 164872 512 true = true ∧ fastPackedPositive row word 164872 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165384 : fastPackedCompare row word 165384 512 true = true ∧ fastPackedPositive row word 165384 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165896 : fastPackedCompare row word 165896 512 true = true ∧ fastPackedPositive row word 165896 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166408 : fastPackedCompare row word 166408 512 true = true ∧ fastPackedPositive row word 166408 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
