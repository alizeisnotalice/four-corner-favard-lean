import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window107013 : fastPackedCompare row word 107013 512 false = true ∧ fastPackedPositive row word 107013 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107525 : fastPackedCompare row word 107525 512 false = true ∧ fastPackedPositive row word 107525 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108037 : fastPackedCompare row word 108037 512 false = true ∧ fastPackedPositive row word 108037 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108549 : fastPackedCompare row word 108549 512 false = true ∧ fastPackedPositive row word 108549 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
