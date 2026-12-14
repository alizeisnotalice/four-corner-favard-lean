import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window91653 : fastPackedCompare row word 91653 512 false = true ∧ fastPackedPositive row word 91653 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92165 : fastPackedCompare row word 92165 512 false = true ∧ fastPackedPositive row word 92165 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92677 : fastPackedCompare row word 92677 512 false = true ∧ fastPackedPositive row word 92677 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93189 : fastPackedCompare row word 93189 512 false = true ∧ fastPackedPositive row word 93189 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
