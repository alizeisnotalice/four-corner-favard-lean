import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window91652 : fastPackedCompare row word 91652 512 false = true ∧ fastPackedPositive row word 91652 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92164 : fastPackedCompare row word 92164 512 false = true ∧ fastPackedPositive row word 92164 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92676 : fastPackedCompare row word 92676 512 false = true ∧ fastPackedPositive row word 92676 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93188 : fastPackedCompare row word 93188 512 false = true ∧ fastPackedPositive row word 93188 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
