import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window166403 : fastPackedCompare row word 166403 512 false = true ∧ fastPackedPositive row word 166403 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166915 : fastPackedCompare row word 166915 512 false = true ∧ fastPackedPositive row word 166915 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167427 : fastPackedCompare row word 167427 512 false = true ∧ fastPackedPositive row word 167427 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167939 : fastPackedCompare row word 167939 512 false = true ∧ fastPackedPositive row word 167939 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
