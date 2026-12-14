import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window37893 : fastPackedCompare row word 37893 512 false = true ∧ fastPackedPositive row word 37893 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38405 : fastPackedCompare row word 38405 512 false = true ∧ fastPackedPositive row word 38405 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window38917 : fastPackedCompare row word 38917 512 false = true ∧ fastPackedPositive row word 38917 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window39429 : fastPackedCompare row word 39429 512 false = true ∧ fastPackedPositive row word 39429 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
