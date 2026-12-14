import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window71172 : fastPackedCompare row word 71172 512 false = true ∧ fastPackedPositive row word 71172 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71684 : fastPackedCompare row word 71684 512 false = true ∧ fastPackedPositive row word 71684 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72196 : fastPackedCompare row word 72196 512 false = true ∧ fastPackedPositive row word 72196 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72708 : fastPackedCompare row word 72708 512 false = true ∧ fastPackedPositive row word 72708 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
