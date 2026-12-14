import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window54787 : fastPackedCompare row word 54787 512 false = true ∧ fastPackedPositive row word 54787 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55299 : fastPackedCompare row word 55299 512 false = true ∧ fastPackedPositive row word 55299 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55811 : fastPackedCompare row word 55811 512 false = true ∧ fastPackedPositive row word 55811 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56323 : fastPackedCompare row word 56323 512 false = true ∧ fastPackedPositive row word 56323 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
