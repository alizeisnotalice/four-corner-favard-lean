import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window216064 : fastPackedCompare row word 216064 512 true = true ∧ fastPackedPositive row word 216064 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window216576 : fastPackedCompare row word 216576 512 true = true ∧ fastPackedPositive row word 216576 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window217088 : fastPackedCompare row word 217088 512 true = true ∧ fastPackedPositive row word 217088 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window217600 : fastPackedCompare row word 217600 512 true = true ∧ fastPackedPositive row word 217600 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
