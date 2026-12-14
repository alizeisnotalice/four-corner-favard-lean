import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window65550 : fastPackedCompare row word 65550 512 false = true ∧ fastPackedPositive row word 65550 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66062 : fastPackedCompare row word 66062 512 false = true ∧ fastPackedPositive row word 66062 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66574 : fastPackedCompare row word 66574 512 false = true ∧ fastPackedPositive row word 66574 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67086 : fastPackedCompare row word 67086 512 false = true ∧ fastPackedPositive row word 67086 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
