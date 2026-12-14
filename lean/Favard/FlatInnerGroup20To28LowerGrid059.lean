import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window108039 : fastPackedCompare row word 108039 512 false = true ∧ fastPackedPositive row word 108039 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108551 : fastPackedCompare row word 108551 512 false = true ∧ fastPackedPositive row word 108551 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109063 : fastPackedCompare row word 109063 512 false = true ∧ fastPackedPositive row word 109063 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109575 : fastPackedCompare row word 109575 512 false = true ∧ fastPackedPositive row word 109575 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
