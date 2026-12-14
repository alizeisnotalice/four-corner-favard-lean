import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window163852 : fastPackedCompare row word 163852 1 false = true ∧ fastPackedPositive row word 163852 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163853 : fastPackedCompare row word 163853 1 false = true ∧ fastPackedPositive row word 163853 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163854 : fastPackedCompare row word 163854 512 false = true ∧ fastPackedPositive row word 163854 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164366 : fastPackedCompare row word 164366 512 false = true ∧ fastPackedPositive row word 164366 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
