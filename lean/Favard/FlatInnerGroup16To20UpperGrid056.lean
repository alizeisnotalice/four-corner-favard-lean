import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window107013 : fastPackedCompare row word 107013 512 true = true ∧ fastPackedPositive row word 107013 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107525 : fastPackedCompare row word 107525 512 true = true ∧ fastPackedPositive row word 107525 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108037 : fastPackedCompare row word 108037 512 true = true ∧ fastPackedPositive row word 108037 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108549 : fastPackedCompare row word 108549 512 true = true ∧ fastPackedPositive row word 108549 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
