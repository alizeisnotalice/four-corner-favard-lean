import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window101895 : fastPackedCompare row word 101895 512 false = true ∧ fastPackedPositive row word 101895 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102407 : fastPackedCompare row word 102407 512 false = true ∧ fastPackedPositive row word 102407 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102919 : fastPackedCompare row word 102919 512 false = true ∧ fastPackedPositive row word 102919 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103431 : fastPackedCompare row word 103431 512 false = true ∧ fastPackedPositive row word 103431 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
