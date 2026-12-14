import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window179214 : fastPackedCompare row word 179214 512 false = true ∧ fastPackedPositive row word 179214 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179726 : fastPackedCompare row word 179726 512 false = true ∧ fastPackedPositive row word 179726 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180238 : fastPackedCompare row word 180238 512 false = true ∧ fastPackedPositive row word 180238 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180750 : fastPackedCompare row word 180750 512 false = true ∧ fastPackedPositive row word 180750 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
