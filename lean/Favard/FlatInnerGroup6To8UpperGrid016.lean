import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window31748 : fastPackedCompare row word 31748 512 true = true ∧ fastPackedPositive row word 31748 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32260 : fastPackedCompare row word 32260 506 true = true ∧ fastPackedPositive row word 32260 506 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32766 : fastPackedCompare row word 32766 1 true = true ∧ fastPackedPositive row word 32766 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32767 : fastPackedCompare row word 32767 2 true = true ∧ fastPackedPositive row word 32767 2 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
