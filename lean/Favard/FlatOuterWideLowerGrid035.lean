import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window58382 : fastPackedCompare row word 58382 512 false = true ∧ fastPackedPositive row word 58382 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58894 : fastPackedCompare row word 58894 512 false = true ∧ fastPackedPositive row word 58894 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59406 : fastPackedCompare row word 59406 512 false = true ∧ fastPackedPositive row word 59406 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59918 : fastPackedCompare row word 59918 512 false = true ∧ fastPackedPositive row word 59918 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
