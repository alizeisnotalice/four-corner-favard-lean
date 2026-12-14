import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window193027 : fastPackedCompare row word 193027 512 false = true ∧ fastPackedPositive row word 193027 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window193539 : fastPackedCompare row word 193539 512 false = true ∧ fastPackedPositive row word 193539 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194051 : fastPackedCompare row word 194051 512 false = true ∧ fastPackedPositive row word 194051 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window194563 : fastPackedCompare row word 194563 512 false = true ∧ fastPackedPositive row word 194563 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
