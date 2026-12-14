import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window60931 : fastPackedCompare row word 60931 512 false = true ∧ fastPackedPositive row word 60931 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61443 : fastPackedCompare row word 61443 512 false = true ∧ fastPackedPositive row word 61443 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61955 : fastPackedCompare row word 61955 512 false = true ∧ fastPackedPositive row word 61955 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62467 : fastPackedCompare row word 62467 512 false = true ∧ fastPackedPositive row word 62467 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
