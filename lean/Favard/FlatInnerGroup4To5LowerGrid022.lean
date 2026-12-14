import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window42498 : fastPackedCompare row word 42498 512 false = true ∧ fastPackedPositive row word 42498 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43010 : fastPackedCompare row word 43010 512 false = true ∧ fastPackedPositive row word 43010 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43522 : fastPackedCompare row word 43522 512 false = true ∧ fastPackedPositive row word 43522 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44034 : fastPackedCompare row word 44034 512 false = true ∧ fastPackedPositive row word 44034 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
