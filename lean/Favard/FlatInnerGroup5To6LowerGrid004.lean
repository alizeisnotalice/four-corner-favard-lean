import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window7171 : fastPackedCompare row word 7171 512 false = true ∧ fastPackedPositive row word 7171 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7683 : fastPackedCompare row word 7683 512 false = true ∧ fastPackedPositive row word 7683 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8195 : fastPackedCompare row word 8195 512 false = true ∧ fastPackedPositive row word 8195 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8707 : fastPackedCompare row word 8707 512 false = true ∧ fastPackedPositive row word 8707 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
