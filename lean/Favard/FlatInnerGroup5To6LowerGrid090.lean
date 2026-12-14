import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window176642 : fastPackedCompare row word 176642 512 false = true ∧ fastPackedPositive row word 176642 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177154 : fastPackedCompare row word 177154 512 false = true ∧ fastPackedPositive row word 177154 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177666 : fastPackedCompare row word 177666 512 false = true ∧ fastPackedPositive row word 177666 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178178 : fastPackedCompare row word 178178 512 false = true ∧ fastPackedPositive row word 178178 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
