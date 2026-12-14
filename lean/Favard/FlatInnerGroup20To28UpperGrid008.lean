import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window13838 : fastPackedCompare row word 13838 512 true = true ∧ fastPackedPositive row word 13838 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14350 : fastPackedCompare row word 14350 512 true = true ∧ fastPackedPositive row word 14350 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14862 : fastPackedCompare row word 14862 512 true = true ∧ fastPackedPositive row word 14862 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15374 : fastPackedCompare row word 15374 512 true = true ∧ fastPackedPositive row word 15374 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
