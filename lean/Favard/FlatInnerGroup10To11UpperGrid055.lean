import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window106499 : fastPackedCompare row word 106499 512 true = true ∧ fastPackedPositive row word 106499 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107011 : fastPackedCompare row word 107011 512 true = true ∧ fastPackedPositive row word 107011 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107523 : fastPackedCompare row word 107523 512 true = true ∧ fastPackedPositive row word 107523 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108035 : fastPackedCompare row word 108035 512 true = true ∧ fastPackedPositive row word 108035 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
