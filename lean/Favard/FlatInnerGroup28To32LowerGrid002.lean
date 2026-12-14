import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window2576 : fastPackedCompare row word 2576 512 false = true ∧ fastPackedPositive row word 2576 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3088 : fastPackedCompare row word 3088 512 false = true ∧ fastPackedPositive row word 3088 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3600 : fastPackedCompare row word 3600 512 false = true ∧ fastPackedPositive row word 3600 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4112 : fastPackedCompare row word 4112 512 false = true ∧ fastPackedPositive row word 4112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
