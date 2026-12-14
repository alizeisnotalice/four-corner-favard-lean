import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window50181 : fastPackedCompare row word 50181 512 false = true ∧ fastPackedPositive row word 50181 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50693 : fastPackedCompare row word 50693 512 false = true ∧ fastPackedPositive row word 50693 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51205 : fastPackedCompare row word 51205 512 false = true ∧ fastPackedPositive row word 51205 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51717 : fastPackedCompare row word 51717 512 false = true ∧ fastPackedPositive row word 51717 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
