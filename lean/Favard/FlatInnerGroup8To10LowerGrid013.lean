import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window25605 : fastPackedCompare row word 25605 512 false = true ∧ fastPackedPositive row word 25605 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26117 : fastPackedCompare row word 26117 512 false = true ∧ fastPackedPositive row word 26117 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26629 : fastPackedCompare row word 26629 512 false = true ∧ fastPackedPositive row word 26629 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27141 : fastPackedCompare row word 27141 512 false = true ∧ fastPackedPositive row word 27141 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
