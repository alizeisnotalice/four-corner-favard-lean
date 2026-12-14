import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window258560 : fastPackedCompare row word 258560 512 false = true ∧ fastPackedPositive row word 258560 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window259072 : fastPackedCompare row word 259072 512 false = true ∧ fastPackedPositive row word 259072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window259584 : fastPackedCompare row word 259584 512 false = true ∧ fastPackedPositive row word 259584 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window260096 : fastPackedCompare row word 260096 512 false = true ∧ fastPackedPositive row word 260096 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
