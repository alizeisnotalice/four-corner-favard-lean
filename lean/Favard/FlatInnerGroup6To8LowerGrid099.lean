import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window195074 : fastPackedCompare row word 195074 512 false = true ∧ fastPackedPositive row word 195074 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window195586 : fastPackedCompare row word 195586 512 false = true ∧ fastPackedPositive row word 195586 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196098 : fastPackedCompare row word 196098 510 false = true ∧ fastPackedPositive row word 196098 510 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
