import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window106498 : fastPackedCompare row word 106498 512 false = true ∧ fastPackedPositive row word 106498 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107010 : fastPackedCompare row word 107010 512 false = true ∧ fastPackedPositive row word 107010 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107522 : fastPackedCompare row word 107522 512 false = true ∧ fastPackedPositive row word 107522 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108034 : fastPackedCompare row word 108034 512 false = true ∧ fastPackedPositive row word 108034 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
