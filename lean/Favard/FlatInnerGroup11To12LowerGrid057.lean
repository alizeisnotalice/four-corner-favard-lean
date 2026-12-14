import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window110595 : fastPackedCompare row word 110595 512 false = true ∧ fastPackedPositive row word 110595 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111107 : fastPackedCompare row word 111107 512 false = true ∧ fastPackedPositive row word 111107 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111619 : fastPackedCompare row word 111619 512 false = true ∧ fastPackedPositive row word 111619 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112131 : fastPackedCompare row word 112131 512 false = true ∧ fastPackedPositive row word 112131 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
