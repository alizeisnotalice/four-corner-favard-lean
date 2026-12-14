import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window164868 : fastPackedCompare row word 164868 512 false = true ∧ fastPackedPositive row word 164868 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165380 : fastPackedCompare row word 165380 512 false = true ∧ fastPackedPositive row word 165380 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165892 : fastPackedCompare row word 165892 512 false = true ∧ fastPackedPositive row word 165892 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166404 : fastPackedCompare row word 166404 512 false = true ∧ fastPackedPositive row word 166404 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
