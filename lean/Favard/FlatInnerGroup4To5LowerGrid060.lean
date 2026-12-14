import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window116738 : fastPackedCompare row word 116738 512 false = true ∧ fastPackedPositive row word 116738 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117250 : fastPackedCompare row word 117250 512 false = true ∧ fastPackedPositive row word 117250 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117762 : fastPackedCompare row word 117762 512 false = true ∧ fastPackedPositive row word 117762 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118274 : fastPackedCompare row word 118274 512 false = true ∧ fastPackedPositive row word 118274 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
