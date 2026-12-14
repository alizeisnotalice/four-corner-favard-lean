import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window87556 : fastPackedCompare row word 87556 512 false = true ∧ fastPackedPositive row word 87556 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88068 : fastPackedCompare row word 88068 512 false = true ∧ fastPackedPositive row word 88068 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88580 : fastPackedCompare row word 88580 512 false = true ∧ fastPackedPositive row word 88580 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89092 : fastPackedCompare row word 89092 512 false = true ∧ fastPackedPositive row word 89092 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
