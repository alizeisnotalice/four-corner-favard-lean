import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window75268 : fastPackedCompare row word 75268 512 false = true ∧ fastPackedPositive row word 75268 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75780 : fastPackedCompare row word 75780 512 false = true ∧ fastPackedPositive row word 75780 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76292 : fastPackedCompare row word 76292 512 false = true ∧ fastPackedPositive row word 76292 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76804 : fastPackedCompare row word 76804 512 false = true ∧ fastPackedPositive row word 76804 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
