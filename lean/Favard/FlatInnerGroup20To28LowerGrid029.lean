import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window54279 : fastPackedCompare row word 54279 512 false = true ∧ fastPackedPositive row word 54279 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54791 : fastPackedCompare row word 54791 512 false = true ∧ fastPackedPositive row word 54791 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55303 : fastPackedCompare row word 55303 512 false = true ∧ fastPackedPositive row word 55303 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55815 : fastPackedCompare row word 55815 512 false = true ∧ fastPackedPositive row word 55815 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
