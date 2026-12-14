import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window48642 : fastPackedCompare row word 48642 512 false = true ∧ fastPackedPositive row word 48642 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49154 : fastPackedCompare row word 49154 512 false = true ∧ fastPackedPositive row word 49154 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49666 : fastPackedCompare row word 49666 512 false = true ∧ fastPackedPositive row word 49666 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50178 : fastPackedCompare row word 50178 512 false = true ∧ fastPackedPositive row word 50178 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
