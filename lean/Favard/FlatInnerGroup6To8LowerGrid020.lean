import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window38402 : fastPackedCompare row word 38402 512 false = true ∧ fastPackedPositive row word 38402 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38914 : fastPackedCompare row word 38914 512 false = true ∧ fastPackedPositive row word 38914 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39426 : fastPackedCompare row word 39426 512 false = true ∧ fastPackedPositive row word 39426 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39938 : fastPackedCompare row word 39938 512 false = true ∧ fastPackedPositive row word 39938 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
