import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window236032 : fastPackedCompare row word 236032 512 false = true ∧ fastPackedPositive row word 236032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window236544 : fastPackedCompare row word 236544 512 false = true ∧ fastPackedPositive row word 236544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window237056 : fastPackedCompare row word 237056 512 false = true ∧ fastPackedPositive row word 237056 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window237568 : fastPackedCompare row word 237568 512 false = true ∧ fastPackedPositive row word 237568 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
