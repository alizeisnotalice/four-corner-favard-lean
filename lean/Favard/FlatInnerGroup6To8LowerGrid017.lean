import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window32769 : fastPackedCompare row word 32769 1 false = true ∧ fastPackedPositive row word 32769 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32770 : fastPackedCompare row word 32770 512 false = true ∧ fastPackedPositive row word 32770 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33282 : fastPackedCompare row word 33282 512 false = true ∧ fastPackedPositive row word 33282 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33794 : fastPackedCompare row word 33794 512 false = true ∧ fastPackedPositive row word 33794 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
