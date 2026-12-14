import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window240128 : fastPackedCompare row word 240128 512 true = true ∧ fastPackedPositive row word 240128 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window240640 : fastPackedCompare row word 240640 512 true = true ∧ fastPackedPositive row word 240640 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241152 : fastPackedCompare row word 241152 512 true = true ∧ fastPackedPositive row word 241152 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window241664 : fastPackedCompare row word 241664 512 true = true ∧ fastPackedPositive row word 241664 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
