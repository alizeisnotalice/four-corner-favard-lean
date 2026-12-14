import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window81930 : fastPackedCompare row word 81930 512 false = true ∧ fastPackedPositive row word 81930 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82442 : fastPackedCompare row word 82442 512 false = true ∧ fastPackedPositive row word 82442 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82954 : fastPackedCompare row word 82954 512 false = true ∧ fastPackedPositive row word 82954 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83466 : fastPackedCompare row word 83466 512 false = true ∧ fastPackedPositive row word 83466 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
