import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window151040 : fastPackedCompare row word 151040 512 false = true ∧ fastPackedPositive row word 151040 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window151552 : fastPackedCompare row word 151552 512 false = true ∧ fastPackedPositive row word 151552 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152064 : fastPackedCompare row word 152064 512 false = true ∧ fastPackedPositive row word 152064 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152576 : fastPackedCompare row word 152576 512 false = true ∧ fastPackedPositive row word 152576 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
