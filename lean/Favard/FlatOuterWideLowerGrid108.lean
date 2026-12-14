import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window181262 : fastPackedCompare row word 181262 512 false = true ∧ fastPackedPositive row word 181262 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181774 : fastPackedCompare row word 181774 512 false = true ∧ fastPackedPositive row word 181774 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182286 : fastPackedCompare row word 182286 512 false = true ∧ fastPackedPositive row word 182286 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182798 : fastPackedCompare row word 182798 512 false = true ∧ fastPackedPositive row word 182798 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
