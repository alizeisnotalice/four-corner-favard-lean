import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window168965 : fastPackedCompare row word 168965 512 true = true ∧ fastPackedPositive row word 168965 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169477 : fastPackedCompare row word 169477 512 true = true ∧ fastPackedPositive row word 169477 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169989 : fastPackedCompare row word 169989 512 true = true ∧ fastPackedPositive row word 169989 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window170501 : fastPackedCompare row word 170501 512 true = true ∧ fastPackedPositive row word 170501 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
