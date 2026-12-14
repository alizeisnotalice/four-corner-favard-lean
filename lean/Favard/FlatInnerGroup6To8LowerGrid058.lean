import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window112642 : fastPackedCompare row word 112642 512 false = true ∧ fastPackedPositive row word 112642 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113154 : fastPackedCompare row word 113154 512 false = true ∧ fastPackedPositive row word 113154 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113666 : fastPackedCompare row word 113666 512 false = true ∧ fastPackedPositive row word 113666 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114178 : fastPackedCompare row word 114178 512 false = true ∧ fastPackedPositive row word 114178 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
