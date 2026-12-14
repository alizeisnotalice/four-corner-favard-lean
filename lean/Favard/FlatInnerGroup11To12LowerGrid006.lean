import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window11270 : fastPackedCompare row word 11270 512 false = true ∧ fastPackedPositive row word 11270 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11782 : fastPackedCompare row word 11782 512 false = true ∧ fastPackedPositive row word 11782 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12294 : fastPackedCompare row word 12294 512 false = true ∧ fastPackedPositive row word 12294 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12806 : fastPackedCompare row word 12806 512 false = true ∧ fastPackedPositive row word 12806 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
