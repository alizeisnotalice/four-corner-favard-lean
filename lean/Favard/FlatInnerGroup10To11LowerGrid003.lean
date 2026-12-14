import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window5126 : fastPackedCompare row word 5126 512 false = true ∧ fastPackedPositive row word 5126 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5638 : fastPackedCompare row word 5638 512 false = true ∧ fastPackedPositive row word 5638 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6150 : fastPackedCompare row word 6150 512 false = true ∧ fastPackedPositive row word 6150 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6662 : fastPackedCompare row word 6662 512 false = true ∧ fastPackedPositive row word 6662 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
