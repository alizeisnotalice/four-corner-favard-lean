import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window164872 : fastPackedCompare row word 164872 512 false = true ∧ fastPackedPositive row word 164872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165384 : fastPackedCompare row word 165384 512 false = true ∧ fastPackedPositive row word 165384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165896 : fastPackedCompare row word 165896 512 false = true ∧ fastPackedPositive row word 165896 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166408 : fastPackedCompare row word 166408 512 false = true ∧ fastPackedPositive row word 166408 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
