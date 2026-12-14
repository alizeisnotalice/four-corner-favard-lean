import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window166920 : fastPackedCompare row word 166920 512 false = true ∧ fastPackedPositive row word 166920 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167432 : fastPackedCompare row word 167432 512 false = true ∧ fastPackedPositive row word 167432 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167944 : fastPackedCompare row word 167944 512 false = true ∧ fastPackedPositive row word 167944 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168456 : fastPackedCompare row word 168456 512 false = true ∧ fastPackedPositive row word 168456 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
