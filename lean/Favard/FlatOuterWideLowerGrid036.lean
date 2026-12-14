import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window60430 : fastPackedCompare row word 60430 512 false = true ∧ fastPackedPositive row word 60430 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60942 : fastPackedCompare row word 60942 512 false = true ∧ fastPackedPositive row word 60942 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61454 : fastPackedCompare row word 61454 512 false = true ∧ fastPackedPositive row word 61454 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61966 : fastPackedCompare row word 61966 512 false = true ∧ fastPackedPositive row word 61966 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
