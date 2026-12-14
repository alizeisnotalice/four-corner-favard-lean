import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window120834 : fastPackedCompare row word 120834 512 false = true ∧ fastPackedPositive row word 120834 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121346 : fastPackedCompare row word 121346 512 false = true ∧ fastPackedPositive row word 121346 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121858 : fastPackedCompare row word 121858 512 false = true ∧ fastPackedPositive row word 121858 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122370 : fastPackedCompare row word 122370 512 false = true ∧ fastPackedPositive row word 122370 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
