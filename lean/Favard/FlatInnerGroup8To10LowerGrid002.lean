import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window3077 : fastPackedCompare row word 3077 512 false = true ∧ fastPackedPositive row word 3077 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3589 : fastPackedCompare row word 3589 512 false = true ∧ fastPackedPositive row word 3589 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4101 : fastPackedCompare row word 4101 512 false = true ∧ fastPackedPositive row word 4101 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4613 : fastPackedCompare row word 4613 512 false = true ∧ fastPackedPositive row word 4613 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
