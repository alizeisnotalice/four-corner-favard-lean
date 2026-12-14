import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window69125 : fastPackedCompare row word 69125 512 false = true ∧ fastPackedPositive row word 69125 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69637 : fastPackedCompare row word 69637 512 false = true ∧ fastPackedPositive row word 69637 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70149 : fastPackedCompare row word 70149 512 false = true ∧ fastPackedPositive row word 70149 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70661 : fastPackedCompare row word 70661 512 false = true ∧ fastPackedPositive row word 70661 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
