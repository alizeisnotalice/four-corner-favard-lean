import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window112643 : fastPackedCompare row word 112643 512 false = true ∧ fastPackedPositive row word 112643 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113155 : fastPackedCompare row word 113155 512 false = true ∧ fastPackedPositive row word 113155 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113667 : fastPackedCompare row word 113667 512 false = true ∧ fastPackedPositive row word 113667 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114179 : fastPackedCompare row word 114179 512 false = true ∧ fastPackedPositive row word 114179 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
