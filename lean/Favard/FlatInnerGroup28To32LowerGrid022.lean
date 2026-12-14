import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window41992 : fastPackedCompare row word 41992 512 false = true ∧ fastPackedPositive row word 41992 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window42504 : fastPackedCompare row word 42504 512 false = true ∧ fastPackedPositive row word 42504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43016 : fastPackedCompare row word 43016 512 false = true ∧ fastPackedPositive row word 43016 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43528 : fastPackedCompare row word 43528 512 false = true ∧ fastPackedPositive row word 43528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
