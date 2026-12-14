import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window124931 : fastPackedCompare row word 124931 512 false = true ∧ fastPackedPositive row word 124931 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125443 : fastPackedCompare row word 125443 512 false = true ∧ fastPackedPositive row word 125443 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125955 : fastPackedCompare row word 125955 512 false = true ∧ fastPackedPositive row word 125955 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126467 : fastPackedCompare row word 126467 512 false = true ∧ fastPackedPositive row word 126467 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
