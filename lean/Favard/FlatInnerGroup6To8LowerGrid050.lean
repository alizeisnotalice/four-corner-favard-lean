import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window97796 : fastPackedCompare row word 97796 506 false = true ∧ fastPackedPositive row word 97796 506 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98302 : fastPackedCompare row word 98302 1 false = true ∧ fastPackedPositive row word 98302 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98303 : fastPackedCompare row word 98303 2 false = true ∧ fastPackedPositive row word 98303 2 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98305 : fastPackedCompare row word 98305 1 false = true ∧ fastPackedPositive row word 98305 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
