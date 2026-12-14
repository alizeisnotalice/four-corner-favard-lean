import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window98306 : fastPackedCompare row word 98306 512 false = true ∧ fastPackedPositive row word 98306 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98818 : fastPackedCompare row word 98818 512 false = true ∧ fastPackedPositive row word 98818 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99330 : fastPackedCompare row word 99330 512 false = true ∧ fastPackedPositive row word 99330 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99842 : fastPackedCompare row word 99842 512 false = true ∧ fastPackedPositive row word 99842 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
