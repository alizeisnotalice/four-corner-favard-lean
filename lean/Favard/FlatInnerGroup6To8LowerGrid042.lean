import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window81412 : fastPackedCompare row word 81412 512 false = true ∧ fastPackedPositive row word 81412 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81924 : fastPackedCompare row word 81924 512 false = true ∧ fastPackedPositive row word 81924 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82436 : fastPackedCompare row word 82436 512 false = true ∧ fastPackedPositive row word 82436 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82948 : fastPackedCompare row word 82948 512 false = true ∧ fastPackedPositive row word 82948 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
