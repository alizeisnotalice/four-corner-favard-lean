import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window25606 : fastPackedCompare row word 25606 512 false = true ∧ fastPackedPositive row word 25606 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26118 : fastPackedCompare row word 26118 512 false = true ∧ fastPackedPositive row word 26118 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26630 : fastPackedCompare row word 26630 512 false = true ∧ fastPackedPositive row word 26630 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27142 : fastPackedCompare row word 27142 512 false = true ∧ fastPackedPositive row word 27142 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
