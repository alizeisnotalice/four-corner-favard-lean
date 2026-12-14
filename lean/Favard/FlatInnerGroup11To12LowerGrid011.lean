import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window21510 : fastPackedCompare row word 21510 512 false = true ∧ fastPackedPositive row word 21510 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22022 : fastPackedCompare row word 22022 512 false = true ∧ fastPackedPositive row word 22022 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22534 : fastPackedCompare row word 22534 512 false = true ∧ fastPackedPositive row word 22534 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23046 : fastPackedCompare row word 23046 512 false = true ∧ fastPackedPositive row word 23046 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
