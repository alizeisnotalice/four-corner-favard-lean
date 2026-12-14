import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window52231 : fastPackedCompare row word 52231 512 false = true ∧ fastPackedPositive row word 52231 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52743 : fastPackedCompare row word 52743 512 false = true ∧ fastPackedPositive row word 52743 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53255 : fastPackedCompare row word 53255 512 false = true ∧ fastPackedPositive row word 53255 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53767 : fastPackedCompare row word 53767 512 false = true ∧ fastPackedPositive row word 53767 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
