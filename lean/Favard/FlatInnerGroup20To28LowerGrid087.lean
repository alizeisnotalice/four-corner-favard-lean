import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window163845 : fastPackedCompare row word 163845 1 false = true ∧ fastPackedPositive row word 163845 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163846 : fastPackedCompare row word 163846 1 false = true ∧ fastPackedPositive row word 163846 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163847 : fastPackedCompare row word 163847 512 false = true ∧ fastPackedPositive row word 163847 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164359 : fastPackedCompare row word 164359 512 false = true ∧ fastPackedPositive row word 164359 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
