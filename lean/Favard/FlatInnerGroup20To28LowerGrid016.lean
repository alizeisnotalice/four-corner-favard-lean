import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window30222 : fastPackedCompare row word 30222 512 false = true ∧ fastPackedPositive row word 30222 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30734 : fastPackedCompare row word 30734 512 false = true ∧ fastPackedPositive row word 30734 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31246 : fastPackedCompare row word 31246 512 false = true ∧ fastPackedPositive row word 31246 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31758 : fastPackedCompare row word 31758 512 false = true ∧ fastPackedPositive row word 31758 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
