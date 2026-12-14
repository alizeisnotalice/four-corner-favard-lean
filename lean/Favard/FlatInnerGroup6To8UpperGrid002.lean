import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window3076 : fastPackedCompare row word 3076 512 true = true ∧ fastPackedPositive row word 3076 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3588 : fastPackedCompare row word 3588 512 true = true ∧ fastPackedPositive row word 3588 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4100 : fastPackedCompare row word 4100 512 true = true ∧ fastPackedPositive row word 4100 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4612 : fastPackedCompare row word 4612 512 true = true ∧ fastPackedPositive row word 4612 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
