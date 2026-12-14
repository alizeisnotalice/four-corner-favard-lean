import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window48133 : fastPackedCompare row word 48133 512 false = true ∧ fastPackedPositive row word 48133 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window48645 : fastPackedCompare row word 48645 512 false = true ∧ fastPackedPositive row word 48645 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49157 : fastPackedCompare row word 49157 512 false = true ∧ fastPackedPositive row word 49157 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window49669 : fastPackedCompare row word 49669 512 false = true ∧ fastPackedPositive row word 49669 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
