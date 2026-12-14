import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window15363 : fastPackedCompare row word 15363 512 false = true ∧ fastPackedPositive row word 15363 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15875 : fastPackedCompare row word 15875 512 false = true ∧ fastPackedPositive row word 15875 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16387 : fastPackedCompare row word 16387 512 false = true ∧ fastPackedPositive row word 16387 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16899 : fastPackedCompare row word 16899 512 false = true ∧ fastPackedPositive row word 16899 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
