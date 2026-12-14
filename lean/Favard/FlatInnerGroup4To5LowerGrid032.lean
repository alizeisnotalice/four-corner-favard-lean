import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window62978 : fastPackedCompare row word 62978 512 false = true ∧ fastPackedPositive row word 62978 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63490 : fastPackedCompare row word 63490 512 false = true ∧ fastPackedPositive row word 63490 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64002 : fastPackedCompare row word 64002 512 false = true ∧ fastPackedPositive row word 64002 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64514 : fastPackedCompare row word 64514 512 false = true ∧ fastPackedPositive row word 64514 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
