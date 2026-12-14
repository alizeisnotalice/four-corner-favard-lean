import Favard.FlatInnerGroup6To8Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Upper
open FlatLanes

theorem window106498 : fastPackedCompare row word 106498 512 true = true ∧ fastPackedPositive row word 106498 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107010 : fastPackedCompare row word 107010 512 true = true ∧ fastPackedPositive row word 107010 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107522 : fastPackedCompare row word 107522 512 true = true ∧ fastPackedPositive row word 107522 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108034 : fastPackedCompare row word 108034 512 true = true ∧ fastPackedPositive row word 108034 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Upper
