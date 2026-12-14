import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window23556 : fastPackedCompare row word 23556 512 true = true ∧ fastPackedPositive row word 23556 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24068 : fastPackedCompare row word 24068 512 true = true ∧ fastPackedPositive row word 24068 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24580 : fastPackedCompare row word 24580 512 true = true ∧ fastPackedPositive row word 24580 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25092 : fastPackedCompare row word 25092 512 true = true ∧ fastPackedPositive row word 25092 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
