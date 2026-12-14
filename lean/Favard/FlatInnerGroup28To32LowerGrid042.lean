import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window79888 : fastPackedCompare row word 79888 512 false = true ∧ fastPackedPositive row word 79888 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80400 : fastPackedCompare row word 80400 512 false = true ∧ fastPackedPositive row word 80400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80912 : fastPackedCompare row word 80912 512 false = true ∧ fastPackedPositive row word 80912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81424 : fastPackedCompare row word 81424 512 false = true ∧ fastPackedPositive row word 81424 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
