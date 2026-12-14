import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window225792 : fastPackedCompare row word 225792 512 false = true ∧ fastPackedPositive row word 225792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window226304 : fastPackedCompare row word 226304 512 false = true ∧ fastPackedPositive row word 226304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window226816 : fastPackedCompare row word 226816 512 false = true ∧ fastPackedPositive row word 226816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window227328 : fastPackedCompare row word 227328 512 false = true ∧ fastPackedPositive row word 227328 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
