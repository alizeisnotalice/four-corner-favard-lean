import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window17411 : fastPackedCompare row word 17411 512 false = true ∧ fastPackedPositive row word 17411 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17923 : fastPackedCompare row word 17923 512 false = true ∧ fastPackedPositive row word 17923 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18435 : fastPackedCompare row word 18435 512 false = true ∧ fastPackedPositive row word 18435 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18947 : fastPackedCompare row word 18947 512 false = true ∧ fastPackedPositive row word 18947 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
