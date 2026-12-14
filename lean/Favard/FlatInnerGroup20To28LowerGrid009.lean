import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window15886 : fastPackedCompare row word 15886 512 false = true ∧ fastPackedPositive row word 15886 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16398 : fastPackedCompare row word 16398 512 false = true ∧ fastPackedPositive row word 16398 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16910 : fastPackedCompare row word 16910 512 false = true ∧ fastPackedPositive row word 16910 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17422 : fastPackedCompare row word 17422 512 false = true ∧ fastPackedPositive row word 17422 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
