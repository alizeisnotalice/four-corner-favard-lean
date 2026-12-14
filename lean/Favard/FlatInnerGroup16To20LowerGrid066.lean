import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window127493 : fastPackedCompare row word 127493 512 false = true ∧ fastPackedPositive row word 127493 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128005 : fastPackedCompare row word 128005 512 false = true ∧ fastPackedPositive row word 128005 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128517 : fastPackedCompare row word 128517 512 false = true ∧ fastPackedPositive row word 128517 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129029 : fastPackedCompare row word 129029 512 false = true ∧ fastPackedPositive row word 129029 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
