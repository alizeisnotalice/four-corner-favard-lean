import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window79882 : fastPackedCompare row word 79882 512 false = true ∧ fastPackedPositive row word 79882 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80394 : fastPackedCompare row word 80394 512 false = true ∧ fastPackedPositive row word 80394 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80906 : fastPackedCompare row word 80906 512 false = true ∧ fastPackedPositive row word 80906 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81418 : fastPackedCompare row word 81418 512 false = true ∧ fastPackedPositive row word 81418 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
