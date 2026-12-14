import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window137216 : fastPackedCompare row word 137216 512 false = true ∧ fastPackedPositive row word 137216 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window137728 : fastPackedCompare row word 137728 512 false = true ∧ fastPackedPositive row word 137728 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138240 : fastPackedCompare row word 138240 512 false = true ∧ fastPackedPositive row word 138240 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138752 : fastPackedCompare row word 138752 512 false = true ∧ fastPackedPositive row word 138752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
