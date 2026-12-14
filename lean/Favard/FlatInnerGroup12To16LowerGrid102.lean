import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window199680 : fastPackedCompare row word 199680 512 false = true ∧ fastPackedPositive row word 199680 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window200192 : fastPackedCompare row word 200192 512 false = true ∧ fastPackedPositive row word 200192 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window200704 : fastPackedCompare row word 200704 512 false = true ∧ fastPackedPositive row word 200704 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window201216 : fastPackedCompare row word 201216 512 false = true ∧ fastPackedPositive row word 201216 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
