import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window110087 : fastPackedCompare row word 110087 512 true = true ∧ fastPackedPositive row word 110087 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window110599 : fastPackedCompare row word 110599 512 true = true ∧ fastPackedPositive row word 110599 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111111 : fastPackedCompare row word 111111 512 true = true ∧ fastPackedPositive row word 111111 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111623 : fastPackedCompare row word 111623 512 true = true ∧ fastPackedPositive row word 111623 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
