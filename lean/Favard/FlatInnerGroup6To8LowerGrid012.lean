import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window23556 : fastPackedCompare row word 23556 512 false = true ∧ fastPackedPositive row word 23556 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24068 : fastPackedCompare row word 24068 512 false = true ∧ fastPackedPositive row word 24068 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24580 : fastPackedCompare row word 24580 512 false = true ∧ fastPackedPositive row word 24580 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25092 : fastPackedCompare row word 25092 512 false = true ∧ fastPackedPositive row word 25092 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
