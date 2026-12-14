import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window56834 : fastPackedCompare row word 56834 512 false = true ∧ fastPackedPositive row word 56834 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57346 : fastPackedCompare row word 57346 512 false = true ∧ fastPackedPositive row word 57346 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57858 : fastPackedCompare row word 57858 512 false = true ∧ fastPackedPositive row word 57858 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58370 : fastPackedCompare row word 58370 512 false = true ∧ fastPackedPositive row word 58370 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
