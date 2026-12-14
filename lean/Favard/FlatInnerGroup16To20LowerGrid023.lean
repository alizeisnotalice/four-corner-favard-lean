import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window44037 : fastPackedCompare row word 44037 512 false = true ∧ fastPackedPositive row word 44037 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44549 : fastPackedCompare row word 44549 512 false = true ∧ fastPackedPositive row word 44549 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45061 : fastPackedCompare row word 45061 512 false = true ∧ fastPackedPositive row word 45061 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window45573 : fastPackedCompare row word 45573 512 false = true ∧ fastPackedPositive row word 45573 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
