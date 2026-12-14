import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window120835 : fastPackedCompare row word 120835 512 false = true ∧ fastPackedPositive row word 120835 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121347 : fastPackedCompare row word 121347 512 false = true ∧ fastPackedPositive row word 121347 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121859 : fastPackedCompare row word 121859 512 false = true ∧ fastPackedPositive row word 121859 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122371 : fastPackedCompare row word 122371 512 false = true ∧ fastPackedPositive row word 122371 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
