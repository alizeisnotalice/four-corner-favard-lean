import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window170499 : fastPackedCompare row word 170499 512 false = true ∧ fastPackedPositive row word 170499 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171011 : fastPackedCompare row word 171011 512 false = true ∧ fastPackedPositive row word 171011 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171523 : fastPackedCompare row word 171523 512 false = true ∧ fastPackedPositive row word 171523 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172035 : fastPackedCompare row word 172035 512 false = true ∧ fastPackedPositive row word 172035 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
