import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window27651 : fastPackedCompare row word 27651 512 false = true ∧ fastPackedPositive row word 27651 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28163 : fastPackedCompare row word 28163 512 false = true ∧ fastPackedPositive row word 28163 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28675 : fastPackedCompare row word 28675 512 false = true ∧ fastPackedPositive row word 28675 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29187 : fastPackedCompare row word 29187 512 false = true ∧ fastPackedPositive row word 29187 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
