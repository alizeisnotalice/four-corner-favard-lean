import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window163328 : fastPackedCompare row word 163328 505 false = true ∧ fastPackedPositive row word 163328 505 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163833 : fastPackedCompare row word 163833 1 false = true ∧ fastPackedPositive row word 163833 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163834 : fastPackedCompare row word 163834 1 false = true ∧ fastPackedPositive row word 163834 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163835 : fastPackedCompare row word 163835 10 false = true ∧ fastPackedPositive row word 163835 10 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
