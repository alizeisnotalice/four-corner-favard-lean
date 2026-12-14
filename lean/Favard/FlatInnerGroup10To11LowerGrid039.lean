import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window75270 : fastPackedCompare row word 75270 512 false = true ∧ fastPackedPositive row word 75270 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75782 : fastPackedCompare row word 75782 512 false = true ∧ fastPackedPositive row word 75782 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76294 : fastPackedCompare row word 76294 512 false = true ∧ fastPackedPositive row word 76294 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76806 : fastPackedCompare row word 76806 512 false = true ∧ fastPackedPositive row word 76806 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
