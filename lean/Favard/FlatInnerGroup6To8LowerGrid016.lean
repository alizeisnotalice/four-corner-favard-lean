import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window31748 : fastPackedCompare row word 31748 512 false = true ∧ fastPackedPositive row word 31748 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32260 : fastPackedCompare row word 32260 506 false = true ∧ fastPackedPositive row word 32260 506 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32766 : fastPackedCompare row word 32766 1 false = true ∧ fastPackedPositive row word 32766 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32767 : fastPackedCompare row word 32767 2 false = true ∧ fastPackedPositive row word 32767 2 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
