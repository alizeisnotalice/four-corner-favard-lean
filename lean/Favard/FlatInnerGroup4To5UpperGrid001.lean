import Favard.FlatInnerGroup4To5Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Upper
open FlatLanes

theorem window1027 : fastPackedCompare row word 1027 512 true = true ∧ fastPackedPositive row word 1027 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1539 : fastPackedCompare row word 1539 512 true = true ∧ fastPackedPositive row word 1539 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2051 : fastPackedCompare row word 2051 512 true = true ∧ fastPackedPositive row word 2051 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2563 : fastPackedCompare row word 2563 512 true = true ∧ fastPackedPositive row word 2563 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Upper
