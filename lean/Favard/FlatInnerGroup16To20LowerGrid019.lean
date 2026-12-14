import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window35845 : fastPackedCompare row word 35845 512 false = true ∧ fastPackedPositive row word 35845 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36357 : fastPackedCompare row word 36357 512 false = true ∧ fastPackedPositive row word 36357 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window36869 : fastPackedCompare row word 36869 512 false = true ∧ fastPackedPositive row word 36869 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window37381 : fastPackedCompare row word 37381 512 false = true ∧ fastPackedPositive row word 37381 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
