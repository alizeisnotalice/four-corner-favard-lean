import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window65550 : fastPackedCompare row word 65550 512 true = true ∧ fastPackedPositive row word 65550 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66062 : fastPackedCompare row word 66062 512 true = true ∧ fastPackedPositive row word 66062 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66574 : fastPackedCompare row word 66574 512 true = true ∧ fastPackedPositive row word 66574 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67086 : fastPackedCompare row word 67086 512 true = true ∧ fastPackedPositive row word 67086 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
