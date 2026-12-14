import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window5646 : fastPackedCompare row word 5646 512 true = true ∧ fastPackedPositive row word 5646 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6158 : fastPackedCompare row word 6158 512 true = true ∧ fastPackedPositive row word 6158 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6670 : fastPackedCompare row word 6670 512 true = true ∧ fastPackedPositive row word 6670 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7182 : fastPackedCompare row word 7182 512 true = true ∧ fastPackedPositive row word 7182 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
