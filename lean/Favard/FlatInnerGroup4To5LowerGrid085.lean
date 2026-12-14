import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window166402 : fastPackedCompare row word 166402 512 false = true ∧ fastPackedPositive row word 166402 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166914 : fastPackedCompare row word 166914 512 false = true ∧ fastPackedPositive row word 166914 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167426 : fastPackedCompare row word 167426 512 false = true ∧ fastPackedPositive row word 167426 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167938 : fastPackedCompare row word 167938 512 false = true ∧ fastPackedPositive row word 167938 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
