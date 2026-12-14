import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window31242 : fastPackedCompare row word 31242 512 true = true ∧ fastPackedPositive row word 31242 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31754 : fastPackedCompare row word 31754 512 true = true ∧ fastPackedPositive row word 31754 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32266 : fastPackedCompare row word 32266 497 true = true ∧ fastPackedPositive row word 32266 497 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32763 : fastPackedCompare row word 32763 1 true = true ∧ fastPackedPositive row word 32763 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
