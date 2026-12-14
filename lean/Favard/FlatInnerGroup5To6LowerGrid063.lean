import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window122882 : fastPackedCompare row word 122882 512 false = true ∧ fastPackedPositive row word 122882 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123394 : fastPackedCompare row word 123394 512 false = true ∧ fastPackedPositive row word 123394 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123906 : fastPackedCompare row word 123906 512 false = true ∧ fastPackedPositive row word 123906 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124418 : fastPackedCompare row word 124418 512 false = true ∧ fastPackedPositive row word 124418 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
