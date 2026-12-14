import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window67076 : fastPackedCompare row word 67076 512 true = true ∧ fastPackedPositive row word 67076 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67588 : fastPackedCompare row word 67588 512 true = true ∧ fastPackedPositive row word 67588 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68100 : fastPackedCompare row word 68100 512 true = true ∧ fastPackedPositive row word 68100 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68612 : fastPackedCompare row word 68612 512 true = true ∧ fastPackedPositive row word 68612 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
