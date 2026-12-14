import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window186882 : fastPackedCompare row word 186882 512 false = true ∧ fastPackedPositive row word 186882 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187394 : fastPackedCompare row word 187394 512 false = true ∧ fastPackedPositive row word 187394 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187906 : fastPackedCompare row word 187906 512 false = true ∧ fastPackedPositive row word 187906 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188418 : fastPackedCompare row word 188418 512 false = true ∧ fastPackedPositive row word 188418 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
