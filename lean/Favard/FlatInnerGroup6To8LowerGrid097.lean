import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window190978 : fastPackedCompare row word 190978 512 false = true ∧ fastPackedPositive row word 190978 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window191490 : fastPackedCompare row word 191490 512 false = true ∧ fastPackedPositive row word 191490 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192002 : fastPackedCompare row word 192002 512 false = true ∧ fastPackedPositive row word 192002 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window192514 : fastPackedCompare row word 192514 512 false = true ∧ fastPackedPositive row word 192514 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
