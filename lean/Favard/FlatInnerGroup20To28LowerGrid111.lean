import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window211968 : fastPackedCompare row word 211968 512 false = true ∧ fastPackedPositive row word 211968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window212480 : fastPackedCompare row word 212480 512 false = true ∧ fastPackedPositive row word 212480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window212992 : fastPackedCompare row word 212992 512 false = true ∧ fastPackedPositive row word 212992 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window213504 : fastPackedCompare row word 213504 512 false = true ∧ fastPackedPositive row word 213504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
