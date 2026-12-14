import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window217600 : fastPackedCompare row word 217600 512 false = true ∧ fastPackedPositive row word 217600 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218112 : fastPackedCompare row word 218112 512 false = true ∧ fastPackedPositive row word 218112 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window218624 : fastPackedCompare row word 218624 512 false = true ∧ fastPackedPositive row word 218624 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window219136 : fastPackedCompare row word 219136 512 false = true ∧ fastPackedPositive row word 219136 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
