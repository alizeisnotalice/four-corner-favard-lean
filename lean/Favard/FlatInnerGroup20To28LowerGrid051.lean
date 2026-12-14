import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window94222 : fastPackedCompare row word 94222 512 false = true ∧ fastPackedPositive row word 94222 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94734 : fastPackedCompare row word 94734 512 false = true ∧ fastPackedPositive row word 94734 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95246 : fastPackedCompare row word 95246 512 false = true ∧ fastPackedPositive row word 95246 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95758 : fastPackedCompare row word 95758 512 false = true ∧ fastPackedPositive row word 95758 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
