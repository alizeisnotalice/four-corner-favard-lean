import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window17414 : fastPackedCompare row word 17414 512 false = true ∧ fastPackedPositive row word 17414 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17926 : fastPackedCompare row word 17926 512 false = true ∧ fastPackedPositive row word 17926 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18438 : fastPackedCompare row word 18438 512 false = true ∧ fastPackedPositive row word 18438 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18950 : fastPackedCompare row word 18950 512 false = true ∧ fastPackedPositive row word 18950 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
