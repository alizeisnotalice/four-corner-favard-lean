import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window195588 : fastPackedCompare row word 195588 512 false = true ∧ fastPackedPositive row word 195588 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196100 : fastPackedCompare row word 196100 508 false = true ∧ fastPackedPositive row word 196100 508 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window196608 : fastPackedCompare row word 196608 512 false = true ∧ fastPackedPositive row word 196608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window197120 : fastPackedCompare row word 197120 512 false = true ∧ fastPackedPositive row word 197120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
