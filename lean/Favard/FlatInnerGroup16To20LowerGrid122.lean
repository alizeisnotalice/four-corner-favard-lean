import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window240640 : fastPackedCompare row word 240640 512 false = true ∧ fastPackedPositive row word 240640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241152 : fastPackedCompare row word 241152 512 false = true ∧ fastPackedPositive row word 241152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241664 : fastPackedCompare row word 241664 512 false = true ∧ fastPackedPositive row word 241664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window242176 : fastPackedCompare row word 242176 512 false = true ∧ fastPackedPositive row word 242176 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
