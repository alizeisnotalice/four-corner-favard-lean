import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window58882 : fastPackedCompare row word 58882 512 false = true ∧ fastPackedPositive row word 58882 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59394 : fastPackedCompare row word 59394 512 false = true ∧ fastPackedPositive row word 59394 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59906 : fastPackedCompare row word 59906 512 false = true ∧ fastPackedPositive row word 59906 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60418 : fastPackedCompare row word 60418 512 false = true ∧ fastPackedPositive row word 60418 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
