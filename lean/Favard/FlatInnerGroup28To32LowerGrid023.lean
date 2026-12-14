import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window44040 : fastPackedCompare row word 44040 512 false = true ∧ fastPackedPositive row word 44040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44552 : fastPackedCompare row word 44552 512 false = true ∧ fastPackedPositive row word 44552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45064 : fastPackedCompare row word 45064 512 false = true ∧ fastPackedPositive row word 45064 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45576 : fastPackedCompare row word 45576 512 false = true ∧ fastPackedPositive row word 45576 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
