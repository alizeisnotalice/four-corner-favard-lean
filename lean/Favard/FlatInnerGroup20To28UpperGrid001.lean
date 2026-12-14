import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window13 : fastPackedCompare row word 13 1 true = true ∧ fastPackedPositive row word 13 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14 : fastPackedCompare row word 14 512 true = true ∧ fastPackedPositive row word 14 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window526 : fastPackedCompare row word 526 512 true = true ∧ fastPackedPositive row word 526 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1038 : fastPackedCompare row word 1038 512 true = true ∧ fastPackedPositive row word 1038 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
