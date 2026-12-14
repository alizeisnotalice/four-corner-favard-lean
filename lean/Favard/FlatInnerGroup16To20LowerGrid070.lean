import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window135680 : fastPackedCompare row word 135680 512 false = true ∧ fastPackedPositive row word 135680 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136192 : fastPackedCompare row word 136192 512 false = true ∧ fastPackedPositive row word 136192 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window136704 : fastPackedCompare row word 136704 512 false = true ∧ fastPackedPositive row word 136704 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137216 : fastPackedCompare row word 137216 512 false = true ∧ fastPackedPositive row word 137216 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
