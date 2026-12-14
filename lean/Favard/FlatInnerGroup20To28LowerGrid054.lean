import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window98310 : fastPackedCompare row word 98310 1 false = true ∧ fastPackedPositive row word 98310 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98311 : fastPackedCompare row word 98311 512 false = true ∧ fastPackedPositive row word 98311 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98823 : fastPackedCompare row word 98823 512 false = true ∧ fastPackedPositive row word 98823 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99335 : fastPackedCompare row word 99335 512 false = true ∧ fastPackedPositive row word 99335 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
