import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window89605 : fastPackedCompare row word 89605 512 false = true ∧ fastPackedPositive row word 89605 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90117 : fastPackedCompare row word 90117 512 false = true ∧ fastPackedPositive row word 90117 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90629 : fastPackedCompare row word 90629 512 false = true ∧ fastPackedPositive row word 90629 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91141 : fastPackedCompare row word 91141 512 false = true ∧ fastPackedPositive row word 91141 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
