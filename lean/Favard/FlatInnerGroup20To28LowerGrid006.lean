import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window9742 : fastPackedCompare row word 9742 512 false = true ∧ fastPackedPositive row word 9742 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10254 : fastPackedCompare row word 10254 512 false = true ∧ fastPackedPositive row word 10254 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10766 : fastPackedCompare row word 10766 512 false = true ∧ fastPackedPositive row word 10766 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11278 : fastPackedCompare row word 11278 512 false = true ∧ fastPackedPositive row word 11278 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
