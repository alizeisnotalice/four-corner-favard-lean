import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window189445 : fastPackedCompare row word 189445 512 false = true ∧ fastPackedPositive row word 189445 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189957 : fastPackedCompare row word 189957 512 false = true ∧ fastPackedPositive row word 189957 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190469 : fastPackedCompare row word 190469 512 false = true ∧ fastPackedPositive row word 190469 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190981 : fastPackedCompare row word 190981 512 false = true ∧ fastPackedPositive row word 190981 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
