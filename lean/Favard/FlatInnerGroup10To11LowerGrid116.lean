import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window229888 : fastPackedCompare row word 229888 512 false = true ∧ fastPackedPositive row word 229888 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window230400 : fastPackedCompare row word 230400 512 false = true ∧ fastPackedPositive row word 230400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window230912 : fastPackedCompare row word 230912 512 false = true ∧ fastPackedPositive row word 230912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window231424 : fastPackedCompare row word 231424 512 false = true ∧ fastPackedPositive row word 231424 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
