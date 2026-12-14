import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window52229 : fastPackedCompare row word 52229 512 false = true ∧ fastPackedPositive row word 52229 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52741 : fastPackedCompare row word 52741 512 false = true ∧ fastPackedPositive row word 52741 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53253 : fastPackedCompare row word 53253 512 false = true ∧ fastPackedPositive row word 53253 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53765 : fastPackedCompare row word 53765 512 false = true ∧ fastPackedPositive row word 53765 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
