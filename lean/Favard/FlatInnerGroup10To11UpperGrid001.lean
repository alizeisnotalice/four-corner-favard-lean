import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window1030 : fastPackedCompare row word 1030 512 true = true ∧ fastPackedPositive row word 1030 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1542 : fastPackedCompare row word 1542 512 true = true ∧ fastPackedPositive row word 1542 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2054 : fastPackedCompare row word 2054 512 true = true ∧ fastPackedPositive row word 2054 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2566 : fastPackedCompare row word 2566 512 true = true ∧ fastPackedPositive row word 2566 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
