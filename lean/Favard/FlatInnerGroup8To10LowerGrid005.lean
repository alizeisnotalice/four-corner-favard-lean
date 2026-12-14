import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window9221 : fastPackedCompare row word 9221 512 false = true ∧ fastPackedPositive row word 9221 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9733 : fastPackedCompare row word 9733 512 false = true ∧ fastPackedPositive row word 9733 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10245 : fastPackedCompare row word 10245 512 false = true ∧ fastPackedPositive row word 10245 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10757 : fastPackedCompare row word 10757 512 false = true ∧ fastPackedPositive row word 10757 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
