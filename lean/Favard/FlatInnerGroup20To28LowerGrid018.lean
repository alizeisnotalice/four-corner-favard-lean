import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window32773 : fastPackedCompare row word 32773 1 false = true ∧ fastPackedPositive row word 32773 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32774 : fastPackedCompare row word 32774 1 false = true ∧ fastPackedPositive row word 32774 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32775 : fastPackedCompare row word 32775 512 false = true ∧ fastPackedPositive row word 32775 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33287 : fastPackedCompare row word 33287 512 false = true ∧ fastPackedPositive row word 33287 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
