import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window9219 : fastPackedCompare row word 9219 512 false = true ∧ fastPackedPositive row word 9219 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9731 : fastPackedCompare row word 9731 512 false = true ∧ fastPackedPositive row word 9731 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10243 : fastPackedCompare row word 10243 512 false = true ∧ fastPackedPositive row word 10243 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10755 : fastPackedCompare row word 10755 512 false = true ∧ fastPackedPositive row word 10755 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
