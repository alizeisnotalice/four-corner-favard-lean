import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window8714 : fastPackedCompare row word 8714 512 false = true ∧ fastPackedPositive row word 8714 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9226 : fastPackedCompare row word 9226 512 false = true ∧ fastPackedPositive row word 9226 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9738 : fastPackedCompare row word 9738 512 false = true ∧ fastPackedPositive row word 9738 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10250 : fastPackedCompare row word 10250 512 false = true ∧ fastPackedPositive row word 10250 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
