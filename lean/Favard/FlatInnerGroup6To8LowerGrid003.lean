import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window5124 : fastPackedCompare row word 5124 512 false = true ∧ fastPackedPositive row word 5124 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5636 : fastPackedCompare row word 5636 512 false = true ∧ fastPackedPositive row word 5636 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6148 : fastPackedCompare row word 6148 512 false = true ∧ fastPackedPositive row word 6148 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6660 : fastPackedCompare row word 6660 512 false = true ∧ fastPackedPositive row word 6660 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
