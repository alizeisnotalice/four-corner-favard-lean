import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window122375 : fastPackedCompare row word 122375 512 false = true ∧ fastPackedPositive row word 122375 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window122887 : fastPackedCompare row word 122887 512 false = true ∧ fastPackedPositive row word 122887 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123399 : fastPackedCompare row word 123399 512 false = true ∧ fastPackedPositive row word 123399 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123911 : fastPackedCompare row word 123911 512 false = true ∧ fastPackedPositive row word 123911 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
