import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window83984 : fastPackedCompare row word 83984 512 false = true ∧ fastPackedPositive row word 83984 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84496 : fastPackedCompare row word 84496 512 false = true ∧ fastPackedPositive row word 84496 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85008 : fastPackedCompare row word 85008 512 false = true ∧ fastPackedPositive row word 85008 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85520 : fastPackedCompare row word 85520 512 false = true ∧ fastPackedPositive row word 85520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
