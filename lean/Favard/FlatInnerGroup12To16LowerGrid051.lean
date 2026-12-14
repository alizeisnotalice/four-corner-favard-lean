import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window98300 : fastPackedCompare row word 98300 1 false = true ∧ fastPackedPositive row word 98300 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98301 : fastPackedCompare row word 98301 6 false = true ∧ fastPackedPositive row word 98301 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98307 : fastPackedCompare row word 98307 1 false = true ∧ fastPackedPositive row word 98307 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98308 : fastPackedCompare row word 98308 512 false = true ∧ fastPackedPositive row word 98308 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
