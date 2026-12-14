import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window175109 : fastPackedCompare row word 175109 512 false = true ∧ fastPackedPositive row word 175109 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175621 : fastPackedCompare row word 175621 512 false = true ∧ fastPackedPositive row word 175621 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176133 : fastPackedCompare row word 176133 512 false = true ∧ fastPackedPositive row word 176133 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176645 : fastPackedCompare row word 176645 512 false = true ∧ fastPackedPositive row word 176645 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
