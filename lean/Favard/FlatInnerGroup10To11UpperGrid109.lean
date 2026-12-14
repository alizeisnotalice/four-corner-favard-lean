import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window215552 : fastPackedCompare row word 215552 512 true = true ∧ fastPackedPositive row word 215552 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window216064 : fastPackedCompare row word 216064 512 true = true ∧ fastPackedPositive row word 216064 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window216576 : fastPackedCompare row word 216576 512 true = true ∧ fastPackedPositive row word 216576 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window217088 : fastPackedCompare row word 217088 512 true = true ∧ fastPackedPositive row word 217088 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
