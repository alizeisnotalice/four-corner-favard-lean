import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window81948 : fastPackedCompare row word 81948 512 false = true ∧ fastPackedPositive row word 81948 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82460 : fastPackedCompare row word 82460 512 false = true ∧ fastPackedPositive row word 82460 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82972 : fastPackedCompare row word 82972 512 false = true ∧ fastPackedPositive row word 82972 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83484 : fastPackedCompare row word 83484 512 false = true ∧ fastPackedPositive row word 83484 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
