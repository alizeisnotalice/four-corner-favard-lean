import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window81936 : fastPackedCompare row word 81936 512 false = true ∧ fastPackedPositive row word 81936 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82448 : fastPackedCompare row word 82448 512 false = true ∧ fastPackedPositive row word 82448 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82960 : fastPackedCompare row word 82960 512 false = true ∧ fastPackedPositive row word 82960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83472 : fastPackedCompare row word 83472 512 false = true ∧ fastPackedPositive row word 83472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
