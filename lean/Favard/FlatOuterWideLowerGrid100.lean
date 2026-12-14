import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window164878 : fastPackedCompare row word 164878 512 false = true ∧ fastPackedPositive row word 164878 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165390 : fastPackedCompare row word 165390 512 false = true ∧ fastPackedPositive row word 165390 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165902 : fastPackedCompare row word 165902 512 false = true ∧ fastPackedPositive row word 165902 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166414 : fastPackedCompare row word 166414 512 false = true ∧ fastPackedPositive row word 166414 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
