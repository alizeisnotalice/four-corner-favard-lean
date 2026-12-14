import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window97795 : fastPackedCompare row word 97795 507 false = true ∧ fastPackedPositive row word 97795 507 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98302 : fastPackedCompare row word 98302 1 false = true ∧ fastPackedPositive row word 98302 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98303 : fastPackedCompare row word 98303 2 false = true ∧ fastPackedPositive row word 98303 2 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98305 : fastPackedCompare row word 98305 1 false = true ∧ fastPackedPositive row word 98305 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
