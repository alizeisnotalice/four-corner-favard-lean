import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window96270 : fastPackedCompare row word 96270 512 false = true ∧ fastPackedPositive row word 96270 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96782 : fastPackedCompare row word 96782 512 false = true ∧ fastPackedPositive row word 96782 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97294 : fastPackedCompare row word 97294 512 false = true ∧ fastPackedPositive row word 97294 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97806 : fastPackedCompare row word 97806 491 false = true ∧ fastPackedPositive row word 97806 491 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
