import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window124930 : fastPackedCompare row word 124930 512 false = true ∧ fastPackedPositive row word 124930 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125442 : fastPackedCompare row word 125442 512 false = true ∧ fastPackedPositive row word 125442 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125954 : fastPackedCompare row word 125954 512 false = true ∧ fastPackedPositive row word 125954 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126466 : fastPackedCompare row word 126466 512 false = true ∧ fastPackedPositive row word 126466 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
