import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window83460 : fastPackedCompare row word 83460 512 false = true ∧ fastPackedPositive row word 83460 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83972 : fastPackedCompare row word 83972 512 false = true ∧ fastPackedPositive row word 83972 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84484 : fastPackedCompare row word 84484 512 false = true ∧ fastPackedPositive row word 84484 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84996 : fastPackedCompare row word 84996 512 false = true ∧ fastPackedPositive row word 84996 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
