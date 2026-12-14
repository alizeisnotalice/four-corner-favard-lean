import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window171015 : fastPackedCompare row word 171015 512 false = true ∧ fastPackedPositive row word 171015 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171527 : fastPackedCompare row word 171527 512 false = true ∧ fastPackedPositive row word 171527 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172039 : fastPackedCompare row word 172039 512 false = true ∧ fastPackedPositive row word 172039 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172551 : fastPackedCompare row word 172551 512 false = true ∧ fastPackedPositive row word 172551 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
