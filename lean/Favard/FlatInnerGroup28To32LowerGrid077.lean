import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window150016 : fastPackedCompare row word 150016 512 false = true ∧ fastPackedPositive row word 150016 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window150528 : fastPackedCompare row word 150528 512 false = true ∧ fastPackedPositive row word 150528 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window151040 : fastPackedCompare row word 151040 512 false = true ∧ fastPackedPositive row word 151040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window151552 : fastPackedCompare row word 151552 512 false = true ∧ fastPackedPositive row word 151552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
