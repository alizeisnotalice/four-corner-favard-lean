import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window97796 : fastPackedCompare row word 97796 506 true = true ∧ fastPackedPositive row word 97796 506 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98302 : fastPackedCompare row word 98302 1 true = true ∧ fastPackedPositive row word 98302 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98303 : fastPackedCompare row word 98303 2 true = true ∧ fastPackedPositive row word 98303 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98305 : fastPackedCompare row word 98305 1 true = true ∧ fastPackedPositive row word 98305 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
