import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window136704 : fastPackedCompare row word 136704 512 true = true ∧ fastPackedPositive row word 136704 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137216 : fastPackedCompare row word 137216 512 true = true ∧ fastPackedPositive row word 137216 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137728 : fastPackedCompare row word 137728 512 true = true ∧ fastPackedPositive row word 137728 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138240 : fastPackedCompare row word 138240 512 true = true ∧ fastPackedPositive row word 138240 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
