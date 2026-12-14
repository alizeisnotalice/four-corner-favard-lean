import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window94218 : fastPackedCompare row word 94218 512 false = true ∧ fastPackedPositive row word 94218 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94730 : fastPackedCompare row word 94730 512 false = true ∧ fastPackedPositive row word 94730 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95242 : fastPackedCompare row word 95242 512 false = true ∧ fastPackedPositive row word 95242 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95754 : fastPackedCompare row word 95754 512 false = true ∧ fastPackedPositive row word 95754 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
