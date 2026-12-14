import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window197632 : fastPackedCompare row word 197632 512 false = true ∧ fastPackedPositive row word 197632 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window198144 : fastPackedCompare row word 198144 512 false = true ∧ fastPackedPositive row word 198144 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window198656 : fastPackedCompare row word 198656 512 false = true ∧ fastPackedPositive row word 198656 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window199168 : fastPackedCompare row word 199168 512 false = true ∧ fastPackedPositive row word 199168 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
