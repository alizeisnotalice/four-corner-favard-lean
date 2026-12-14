import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window14858 : fastPackedCompare row word 14858 512 false = true ∧ fastPackedPositive row word 14858 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15370 : fastPackedCompare row word 15370 512 false = true ∧ fastPackedPositive row word 15370 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15882 : fastPackedCompare row word 15882 512 false = true ∧ fastPackedPositive row word 15882 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16394 : fastPackedCompare row word 16394 512 false = true ∧ fastPackedPositive row word 16394 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
