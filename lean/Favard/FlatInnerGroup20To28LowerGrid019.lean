import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window33799 : fastPackedCompare row word 33799 512 false = true ∧ fastPackedPositive row word 33799 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34311 : fastPackedCompare row word 34311 512 false = true ∧ fastPackedPositive row word 34311 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34823 : fastPackedCompare row word 34823 512 false = true ∧ fastPackedPositive row word 34823 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35335 : fastPackedCompare row word 35335 512 false = true ∧ fastPackedPositive row word 35335 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
