import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window93701 : fastPackedCompare row word 93701 512 false = true ∧ fastPackedPositive row word 93701 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94213 : fastPackedCompare row word 94213 512 false = true ∧ fastPackedPositive row word 94213 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94725 : fastPackedCompare row word 94725 512 false = true ∧ fastPackedPositive row word 94725 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95237 : fastPackedCompare row word 95237 512 false = true ∧ fastPackedPositive row word 95237 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
