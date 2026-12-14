import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window168967 : fastPackedCompare row word 168967 512 false = true ∧ fastPackedPositive row word 168967 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169479 : fastPackedCompare row word 169479 512 false = true ∧ fastPackedPositive row word 169479 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169991 : fastPackedCompare row word 169991 512 false = true ∧ fastPackedPositive row word 169991 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window170503 : fastPackedCompare row word 170503 512 false = true ∧ fastPackedPositive row word 170503 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
