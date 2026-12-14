import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window180738 : fastPackedCompare row word 180738 512 true = true ∧ fastPackedPositive row word 180738 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181250 : fastPackedCompare row word 181250 512 true = true ∧ fastPackedPositive row word 181250 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181762 : fastPackedCompare row word 181762 512 true = true ∧ fastPackedPositive row word 181762 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182274 : fastPackedCompare row word 182274 512 true = true ∧ fastPackedPositive row word 182274 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
