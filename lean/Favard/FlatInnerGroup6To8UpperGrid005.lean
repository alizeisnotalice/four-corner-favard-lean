import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window9220 : fastPackedCompare row word 9220 512 true = true ∧ fastPackedPositive row word 9220 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9732 : fastPackedCompare row word 9732 512 true = true ∧ fastPackedPositive row word 9732 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10244 : fastPackedCompare row word 10244 512 true = true ∧ fastPackedPositive row word 10244 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10756 : fastPackedCompare row word 10756 512 true = true ∧ fastPackedPositive row word 10756 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
