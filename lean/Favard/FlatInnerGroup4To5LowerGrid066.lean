import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window129026 : fastPackedCompare row word 129026 512 false = true ∧ fastPackedPositive row word 129026 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129538 : fastPackedCompare row word 129538 512 false = true ∧ fastPackedPositive row word 129538 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130050 : fastPackedCompare row word 130050 512 false = true ∧ fastPackedPositive row word 130050 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130562 : fastPackedCompare row word 130562 510 false = true ∧ fastPackedPositive row word 130562 510 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
