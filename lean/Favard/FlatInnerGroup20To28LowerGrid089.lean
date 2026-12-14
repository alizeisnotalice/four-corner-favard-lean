import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window166919 : fastPackedCompare row word 166919 512 false = true ∧ fastPackedPositive row word 166919 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167431 : fastPackedCompare row word 167431 512 false = true ∧ fastPackedPositive row word 167431 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167943 : fastPackedCompare row word 167943 512 false = true ∧ fastPackedPositive row word 167943 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168455 : fastPackedCompare row word 168455 512 false = true ∧ fastPackedPositive row word 168455 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
