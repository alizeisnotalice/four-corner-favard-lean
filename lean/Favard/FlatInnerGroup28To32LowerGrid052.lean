import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window98824 : fastPackedCompare row word 98824 512 false = true ∧ fastPackedPositive row word 98824 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99336 : fastPackedCompare row word 99336 512 false = true ∧ fastPackedPositive row word 99336 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99848 : fastPackedCompare row word 99848 512 false = true ∧ fastPackedPositive row word 99848 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100360 : fastPackedCompare row word 100360 512 false = true ∧ fastPackedPositive row word 100360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
