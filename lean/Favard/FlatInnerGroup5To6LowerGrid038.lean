import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window73219 : fastPackedCompare row word 73219 512 false = true ∧ fastPackedPositive row word 73219 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73731 : fastPackedCompare row word 73731 512 false = true ∧ fastPackedPositive row word 73731 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74243 : fastPackedCompare row word 74243 512 false = true ∧ fastPackedPositive row word 74243 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74755 : fastPackedCompare row word 74755 512 false = true ∧ fastPackedPositive row word 74755 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
