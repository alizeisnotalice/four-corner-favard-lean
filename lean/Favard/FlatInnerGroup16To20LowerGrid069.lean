import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window133632 : fastPackedCompare row word 133632 512 false = true ∧ fastPackedPositive row word 133632 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window134144 : fastPackedCompare row word 134144 512 false = true ∧ fastPackedPositive row word 134144 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window134656 : fastPackedCompare row word 134656 512 false = true ∧ fastPackedPositive row word 134656 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window135168 : fastPackedCompare row word 135168 512 false = true ∧ fastPackedPositive row word 135168 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
