import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window129027 : fastPackedCompare row word 129027 512 false = true ∧ fastPackedPositive row word 129027 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129539 : fastPackedCompare row word 129539 512 false = true ∧ fastPackedPositive row word 129539 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130051 : fastPackedCompare row word 130051 512 false = true ∧ fastPackedPositive row word 130051 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130563 : fastPackedCompare row word 130563 509 false = true ∧ fastPackedPositive row word 130563 509 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
