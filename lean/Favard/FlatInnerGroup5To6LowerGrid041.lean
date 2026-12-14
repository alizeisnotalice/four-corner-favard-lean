import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window79363 : fastPackedCompare row word 79363 512 false = true ∧ fastPackedPositive row word 79363 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79875 : fastPackedCompare row word 79875 512 false = true ∧ fastPackedPositive row word 79875 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80387 : fastPackedCompare row word 80387 512 false = true ∧ fastPackedPositive row word 80387 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80899 : fastPackedCompare row word 80899 512 false = true ∧ fastPackedPositive row word 80899 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
