import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window79364 : fastPackedCompare row word 79364 512 false = true ∧ fastPackedPositive row word 79364 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79876 : fastPackedCompare row word 79876 512 false = true ∧ fastPackedPositive row word 79876 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80388 : fastPackedCompare row word 80388 512 false = true ∧ fastPackedPositive row word 80388 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80900 : fastPackedCompare row word 80900 512 false = true ∧ fastPackedPositive row word 80900 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
