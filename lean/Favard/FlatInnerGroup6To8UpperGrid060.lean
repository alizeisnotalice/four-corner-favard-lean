import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window116738 : fastPackedCompare row word 116738 512 true = true ∧ fastPackedPositive row word 116738 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117250 : fastPackedCompare row word 117250 512 true = true ∧ fastPackedPositive row word 117250 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117762 : fastPackedCompare row word 117762 512 true = true ∧ fastPackedPositive row word 117762 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118274 : fastPackedCompare row word 118274 512 true = true ∧ fastPackedPositive row word 118274 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
