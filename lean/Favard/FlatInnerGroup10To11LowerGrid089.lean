import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window174595 : fastPackedCompare row word 174595 512 false = true ∧ fastPackedPositive row word 174595 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175107 : fastPackedCompare row word 175107 512 false = true ∧ fastPackedPositive row word 175107 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175619 : fastPackedCompare row word 175619 512 false = true ∧ fastPackedPositive row word 175619 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176131 : fastPackedCompare row word 176131 512 false = true ∧ fastPackedPositive row word 176131 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
