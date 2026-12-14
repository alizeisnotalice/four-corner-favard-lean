import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window54276 : fastPackedCompare row word 54276 512 false = true ∧ fastPackedPositive row word 54276 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54788 : fastPackedCompare row word 54788 512 false = true ∧ fastPackedPositive row word 54788 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55300 : fastPackedCompare row word 55300 512 false = true ∧ fastPackedPositive row word 55300 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55812 : fastPackedCompare row word 55812 512 false = true ∧ fastPackedPositive row word 55812 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
