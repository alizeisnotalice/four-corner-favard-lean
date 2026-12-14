import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window254464 : fastPackedCompare row word 254464 512 false = true ∧ fastPackedPositive row word 254464 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window254976 : fastPackedCompare row word 254976 512 false = true ∧ fastPackedPositive row word 254976 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window255488 : fastPackedCompare row word 255488 512 false = true ∧ fastPackedPositive row word 255488 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window256000 : fastPackedCompare row word 256000 512 false = true ∧ fastPackedPositive row word 256000 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
