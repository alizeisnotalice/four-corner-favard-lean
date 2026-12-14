import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window122382 : fastPackedCompare row word 122382 512 false = true ∧ fastPackedPositive row word 122382 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122894 : fastPackedCompare row word 122894 512 false = true ∧ fastPackedPositive row word 122894 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123406 : fastPackedCompare row word 123406 512 false = true ∧ fastPackedPositive row word 123406 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123918 : fastPackedCompare row word 123918 512 false = true ∧ fastPackedPositive row word 123918 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
