import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window23558 : fastPackedCompare row word 23558 512 false = true ∧ fastPackedPositive row word 23558 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24070 : fastPackedCompare row word 24070 512 false = true ∧ fastPackedPositive row word 24070 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24582 : fastPackedCompare row word 24582 512 false = true ∧ fastPackedPositive row word 24582 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25094 : fastPackedCompare row word 25094 512 false = true ∧ fastPackedPositive row word 25094 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
