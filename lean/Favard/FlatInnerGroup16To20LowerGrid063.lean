import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window121349 : fastPackedCompare row word 121349 512 false = true ∧ fastPackedPositive row word 121349 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window121861 : fastPackedCompare row word 121861 512 false = true ∧ fastPackedPositive row word 121861 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122373 : fastPackedCompare row word 122373 512 false = true ∧ fastPackedPositive row word 122373 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122885 : fastPackedCompare row word 122885 512 false = true ∧ fastPackedPositive row word 122885 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
