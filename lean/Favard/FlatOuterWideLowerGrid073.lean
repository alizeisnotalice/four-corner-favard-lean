import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window116238 : fastPackedCompare row word 116238 512 false = true ∧ fastPackedPositive row word 116238 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116750 : fastPackedCompare row word 116750 512 false = true ∧ fastPackedPositive row word 116750 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117262 : fastPackedCompare row word 117262 512 false = true ∧ fastPackedPositive row word 117262 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117774 : fastPackedCompare row word 117774 512 false = true ∧ fastPackedPositive row word 117774 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
