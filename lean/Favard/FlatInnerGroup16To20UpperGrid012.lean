import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window23050 : fastPackedCompare row word 23050 512 true = true ∧ fastPackedPositive row word 23050 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23562 : fastPackedCompare row word 23562 512 true = true ∧ fastPackedPositive row word 23562 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24074 : fastPackedCompare row word 24074 512 true = true ∧ fastPackedPositive row word 24074 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24586 : fastPackedCompare row word 24586 512 true = true ∧ fastPackedPositive row word 24586 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
