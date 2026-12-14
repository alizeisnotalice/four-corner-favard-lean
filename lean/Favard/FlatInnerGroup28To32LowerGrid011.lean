import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window21008 : fastPackedCompare row word 21008 512 false = true ∧ fastPackedPositive row word 21008 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21520 : fastPackedCompare row word 21520 512 false = true ∧ fastPackedPositive row word 21520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22032 : fastPackedCompare row word 22032 512 false = true ∧ fastPackedPositive row word 22032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22544 : fastPackedCompare row word 22544 512 false = true ∧ fastPackedPositive row word 22544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
