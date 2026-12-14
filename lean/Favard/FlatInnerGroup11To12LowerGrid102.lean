import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window201216 : fastPackedCompare row word 201216 512 false = true ∧ fastPackedPositive row word 201216 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window201728 : fastPackedCompare row word 201728 512 false = true ∧ fastPackedPositive row word 201728 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window202240 : fastPackedCompare row word 202240 512 false = true ∧ fastPackedPositive row word 202240 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window202752 : fastPackedCompare row word 202752 512 false = true ∧ fastPackedPositive row word 202752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
