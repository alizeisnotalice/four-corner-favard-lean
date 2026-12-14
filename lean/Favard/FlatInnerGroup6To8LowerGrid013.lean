import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window25604 : fastPackedCompare row word 25604 512 false = true ∧ fastPackedPositive row word 25604 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26116 : fastPackedCompare row word 26116 512 false = true ∧ fastPackedPositive row word 26116 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26628 : fastPackedCompare row word 26628 512 false = true ∧ fastPackedPositive row word 26628 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27140 : fastPackedCompare row word 27140 512 false = true ∧ fastPackedPositive row word 27140 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
