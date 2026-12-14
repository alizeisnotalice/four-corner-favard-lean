import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window185351 : fastPackedCompare row word 185351 512 false = true ∧ fastPackedPositive row word 185351 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185863 : fastPackedCompare row word 185863 512 false = true ∧ fastPackedPositive row word 185863 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186375 : fastPackedCompare row word 186375 512 false = true ∧ fastPackedPositive row word 186375 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186887 : fastPackedCompare row word 186887 512 false = true ∧ fastPackedPositive row word 186887 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
