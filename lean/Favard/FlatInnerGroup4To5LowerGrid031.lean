import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window60930 : fastPackedCompare row word 60930 512 false = true ∧ fastPackedPositive row word 60930 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61442 : fastPackedCompare row word 61442 512 false = true ∧ fastPackedPositive row word 61442 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61954 : fastPackedCompare row word 61954 512 false = true ∧ fastPackedPositive row word 61954 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62466 : fastPackedCompare row word 62466 512 false = true ∧ fastPackedPositive row word 62466 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
