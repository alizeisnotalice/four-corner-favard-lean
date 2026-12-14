import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window109061 : fastPackedCompare row word 109061 512 false = true ∧ fastPackedPositive row word 109061 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109573 : fastPackedCompare row word 109573 512 false = true ∧ fastPackedPositive row word 109573 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110085 : fastPackedCompare row word 110085 512 false = true ∧ fastPackedPositive row word 110085 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110597 : fastPackedCompare row word 110597 512 false = true ∧ fastPackedPositive row word 110597 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
