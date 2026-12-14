import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window81414 : fastPackedCompare row word 81414 512 false = true ∧ fastPackedPositive row word 81414 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81926 : fastPackedCompare row word 81926 512 false = true ∧ fastPackedPositive row word 81926 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82438 : fastPackedCompare row word 82438 512 false = true ∧ fastPackedPositive row word 82438 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82950 : fastPackedCompare row word 82950 512 false = true ∧ fastPackedPositive row word 82950 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
