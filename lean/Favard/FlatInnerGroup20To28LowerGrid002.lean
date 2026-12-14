import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window1550 : fastPackedCompare row word 1550 512 false = true ∧ fastPackedPositive row word 1550 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2062 : fastPackedCompare row word 2062 512 false = true ∧ fastPackedPositive row word 2062 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2574 : fastPackedCompare row word 2574 512 false = true ∧ fastPackedPositive row word 2574 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3086 : fastPackedCompare row word 3086 512 false = true ∧ fastPackedPositive row word 3086 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
