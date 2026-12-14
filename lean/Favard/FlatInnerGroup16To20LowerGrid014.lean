import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window27146 : fastPackedCompare row word 27146 512 false = true ∧ fastPackedPositive row word 27146 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27658 : fastPackedCompare row word 27658 512 false = true ∧ fastPackedPositive row word 27658 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28170 : fastPackedCompare row word 28170 512 false = true ∧ fastPackedPositive row word 28170 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28682 : fastPackedCompare row word 28682 512 false = true ∧ fastPackedPositive row word 28682 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
