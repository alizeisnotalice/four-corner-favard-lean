import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window52738 : fastPackedCompare row word 52738 512 false = true ∧ fastPackedPositive row word 52738 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53250 : fastPackedCompare row word 53250 512 false = true ∧ fastPackedPositive row word 53250 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53762 : fastPackedCompare row word 53762 512 false = true ∧ fastPackedPositive row word 53762 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54274 : fastPackedCompare row word 54274 512 false = true ∧ fastPackedPositive row word 54274 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
