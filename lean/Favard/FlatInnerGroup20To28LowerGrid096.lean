import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window181255 : fastPackedCompare row word 181255 512 false = true ∧ fastPackedPositive row word 181255 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181767 : fastPackedCompare row word 181767 512 false = true ∧ fastPackedPositive row word 181767 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182279 : fastPackedCompare row word 182279 512 false = true ∧ fastPackedPositive row word 182279 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182791 : fastPackedCompare row word 182791 512 false = true ∧ fastPackedPositive row word 182791 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
