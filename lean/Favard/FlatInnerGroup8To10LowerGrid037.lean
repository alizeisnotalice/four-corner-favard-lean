import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window71173 : fastPackedCompare row word 71173 512 false = true ∧ fastPackedPositive row word 71173 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71685 : fastPackedCompare row word 71685 512 false = true ∧ fastPackedPositive row word 71685 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72197 : fastPackedCompare row word 72197 512 false = true ∧ fastPackedPositive row word 72197 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72709 : fastPackedCompare row word 72709 512 false = true ∧ fastPackedPositive row word 72709 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
