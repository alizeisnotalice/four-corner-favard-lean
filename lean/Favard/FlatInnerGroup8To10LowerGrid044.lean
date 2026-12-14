import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window85509 : fastPackedCompare row word 85509 512 false = true ∧ fastPackedPositive row word 85509 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86021 : fastPackedCompare row word 86021 512 false = true ∧ fastPackedPositive row word 86021 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86533 : fastPackedCompare row word 86533 512 false = true ∧ fastPackedPositive row word 86533 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87045 : fastPackedCompare row word 87045 512 false = true ∧ fastPackedPositive row word 87045 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
