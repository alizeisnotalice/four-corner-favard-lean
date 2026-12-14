import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window226304 : fastPackedCompare row word 226304 512 false = true ∧ fastPackedPositive row word 226304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window226816 : fastPackedCompare row word 226816 512 false = true ∧ fastPackedPositive row word 226816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window227328 : fastPackedCompare row word 227328 512 false = true ∧ fastPackedPositive row word 227328 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window227840 : fastPackedCompare row word 227840 512 false = true ∧ fastPackedPositive row word 227840 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
