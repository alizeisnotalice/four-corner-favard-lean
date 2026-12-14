import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window7173 : fastPackedCompare row word 7173 512 false = true ∧ fastPackedPositive row word 7173 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7685 : fastPackedCompare row word 7685 512 false = true ∧ fastPackedPositive row word 7685 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8197 : fastPackedCompare row word 8197 512 false = true ∧ fastPackedPositive row word 8197 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8709 : fastPackedCompare row word 8709 512 false = true ∧ fastPackedPositive row word 8709 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
