import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window122883 : fastPackedCompare row word 122883 512 false = true ∧ fastPackedPositive row word 122883 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123395 : fastPackedCompare row word 123395 512 false = true ∧ fastPackedPositive row word 123395 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123907 : fastPackedCompare row word 123907 512 false = true ∧ fastPackedPositive row word 123907 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124419 : fastPackedCompare row word 124419 512 false = true ∧ fastPackedPositive row word 124419 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
