import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window19460 : fastPackedCompare row word 19460 512 false = true ∧ fastPackedPositive row word 19460 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19972 : fastPackedCompare row word 19972 512 false = true ∧ fastPackedPositive row word 19972 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20484 : fastPackedCompare row word 20484 512 false = true ∧ fastPackedPositive row word 20484 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20996 : fastPackedCompare row word 20996 512 false = true ∧ fastPackedPositive row word 20996 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
