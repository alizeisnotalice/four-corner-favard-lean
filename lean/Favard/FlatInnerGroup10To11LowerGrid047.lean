import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window91654 : fastPackedCompare row word 91654 512 false = true ∧ fastPackedPositive row word 91654 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92166 : fastPackedCompare row word 92166 512 false = true ∧ fastPackedPositive row word 92166 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92678 : fastPackedCompare row word 92678 512 false = true ∧ fastPackedPositive row word 92678 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93190 : fastPackedCompare row word 93190 512 false = true ∧ fastPackedPositive row word 93190 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
