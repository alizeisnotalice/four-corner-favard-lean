import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window56334 : fastPackedCompare row word 56334 512 false = true ∧ fastPackedPositive row word 56334 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56846 : fastPackedCompare row word 56846 512 false = true ∧ fastPackedPositive row word 56846 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57358 : fastPackedCompare row word 57358 512 false = true ∧ fastPackedPositive row word 57358 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57870 : fastPackedCompare row word 57870 512 false = true ∧ fastPackedPositive row word 57870 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
