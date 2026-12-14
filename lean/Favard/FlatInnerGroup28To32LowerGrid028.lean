import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window54280 : fastPackedCompare row word 54280 512 false = true ∧ fastPackedPositive row word 54280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54792 : fastPackedCompare row word 54792 512 false = true ∧ fastPackedPositive row word 54792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55304 : fastPackedCompare row word 55304 512 false = true ∧ fastPackedPositive row word 55304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55816 : fastPackedCompare row word 55816 512 false = true ∧ fastPackedPositive row word 55816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
