import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window114690 : fastPackedCompare row word 114690 512 false = true ∧ fastPackedPositive row word 114690 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115202 : fastPackedCompare row word 115202 512 false = true ∧ fastPackedPositive row word 115202 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115714 : fastPackedCompare row word 115714 512 false = true ∧ fastPackedPositive row word 115714 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116226 : fastPackedCompare row word 116226 512 false = true ∧ fastPackedPositive row word 116226 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
