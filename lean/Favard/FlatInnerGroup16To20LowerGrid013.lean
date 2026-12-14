import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window25098 : fastPackedCompare row word 25098 512 false = true ∧ fastPackedPositive row word 25098 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25610 : fastPackedCompare row word 25610 512 false = true ∧ fastPackedPositive row word 25610 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26122 : fastPackedCompare row word 26122 512 false = true ∧ fastPackedPositive row word 26122 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26634 : fastPackedCompare row word 26634 512 false = true ∧ fastPackedPositive row word 26634 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
