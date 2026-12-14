import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window21507 : fastPackedCompare row word 21507 512 false = true ∧ fastPackedPositive row word 21507 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22019 : fastPackedCompare row word 22019 512 false = true ∧ fastPackedPositive row word 22019 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22531 : fastPackedCompare row word 22531 512 false = true ∧ fastPackedPositive row word 22531 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23043 : fastPackedCompare row word 23043 512 false = true ∧ fastPackedPositive row word 23043 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
