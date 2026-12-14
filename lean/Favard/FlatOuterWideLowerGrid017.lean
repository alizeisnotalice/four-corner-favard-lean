import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window28188 : fastPackedCompare row word 28188 512 false = true ∧ fastPackedPositive row word 28188 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28700 : fastPackedCompare row word 28700 512 false = true ∧ fastPackedPositive row word 28700 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29212 : fastPackedCompare row word 29212 512 false = true ∧ fastPackedPositive row word 29212 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29724 : fastPackedCompare row word 29724 512 false = true ∧ fastPackedPositive row word 29724 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
