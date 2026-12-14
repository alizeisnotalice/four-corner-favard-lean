import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window152064 : fastPackedCompare row word 152064 512 false = true ∧ fastPackedPositive row word 152064 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152576 : fastPackedCompare row word 152576 512 false = true ∧ fastPackedPositive row word 152576 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window153088 : fastPackedCompare row word 153088 512 false = true ∧ fastPackedPositive row word 153088 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window153600 : fastPackedCompare row word 153600 512 false = true ∧ fastPackedPositive row word 153600 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
