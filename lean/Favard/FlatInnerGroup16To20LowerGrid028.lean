import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window54277 : fastPackedCompare row word 54277 512 false = true ∧ fastPackedPositive row word 54277 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54789 : fastPackedCompare row word 54789 512 false = true ∧ fastPackedPositive row word 54789 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55301 : fastPackedCompare row word 55301 512 false = true ∧ fastPackedPositive row word 55301 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55813 : fastPackedCompare row word 55813 512 false = true ∧ fastPackedPositive row word 55813 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
