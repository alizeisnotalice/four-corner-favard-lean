import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window1028 : fastPackedCompare row word 1028 512 false = true ∧ fastPackedPositive row word 1028 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1540 : fastPackedCompare row word 1540 512 false = true ∧ fastPackedPositive row word 1540 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2052 : fastPackedCompare row word 2052 512 false = true ∧ fastPackedPositive row word 2052 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2564 : fastPackedCompare row word 2564 512 false = true ∧ fastPackedPositive row word 2564 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
