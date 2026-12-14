import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window50690 : fastPackedCompare row word 50690 512 false = true ∧ fastPackedPositive row word 50690 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51202 : fastPackedCompare row word 51202 512 false = true ∧ fastPackedPositive row word 51202 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51714 : fastPackedCompare row word 51714 512 false = true ∧ fastPackedPositive row word 51714 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52226 : fastPackedCompare row word 52226 512 false = true ∧ fastPackedPositive row word 52226 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
