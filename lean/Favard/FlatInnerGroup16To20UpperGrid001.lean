import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window522 : fastPackedCompare row word 522 512 true = true ∧ fastPackedPositive row word 522 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1034 : fastPackedCompare row word 1034 512 true = true ∧ fastPackedPositive row word 1034 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1546 : fastPackedCompare row word 1546 512 true = true ∧ fastPackedPositive row word 1546 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2058 : fastPackedCompare row word 2058 512 true = true ∧ fastPackedPositive row word 2058 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
