import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window100354 : fastPackedCompare row word 100354 512 false = true ∧ fastPackedPositive row word 100354 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100866 : fastPackedCompare row word 100866 512 false = true ∧ fastPackedPositive row word 100866 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101378 : fastPackedCompare row word 101378 512 false = true ∧ fastPackedPositive row word 101378 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101890 : fastPackedCompare row word 101890 512 false = true ∧ fastPackedPositive row word 101890 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
