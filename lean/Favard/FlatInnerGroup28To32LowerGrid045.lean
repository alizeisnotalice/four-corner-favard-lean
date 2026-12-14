import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window86032 : fastPackedCompare row word 86032 512 false = true ∧ fastPackedPositive row word 86032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86544 : fastPackedCompare row word 86544 512 false = true ∧ fastPackedPositive row word 86544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87056 : fastPackedCompare row word 87056 512 false = true ∧ fastPackedPositive row word 87056 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87568 : fastPackedCompare row word 87568 512 false = true ∧ fastPackedPositive row word 87568 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
