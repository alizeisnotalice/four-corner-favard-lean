import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window93700 : fastPackedCompare row word 93700 512 false = true ∧ fastPackedPositive row word 93700 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94212 : fastPackedCompare row word 94212 512 false = true ∧ fastPackedPositive row word 94212 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window94724 : fastPackedCompare row word 94724 512 false = true ∧ fastPackedPositive row word 94724 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window95236 : fastPackedCompare row word 95236 512 false = true ∧ fastPackedPositive row word 95236 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
