import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window48135 : fastPackedCompare row word 48135 512 false = true ∧ fastPackedPositive row word 48135 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48647 : fastPackedCompare row word 48647 512 false = true ∧ fastPackedPositive row word 48647 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49159 : fastPackedCompare row word 49159 512 false = true ∧ fastPackedPositive row word 49159 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49671 : fastPackedCompare row word 49671 512 false = true ∧ fastPackedPositive row word 49671 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
