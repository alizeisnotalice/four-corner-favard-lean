import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window65544 : fastPackedCompare row word 65544 512 false = true ∧ fastPackedPositive row word 65544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66056 : fastPackedCompare row word 66056 512 false = true ∧ fastPackedPositive row word 66056 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66568 : fastPackedCompare row word 66568 512 false = true ∧ fastPackedPositive row word 66568 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67080 : fastPackedCompare row word 67080 512 false = true ∧ fastPackedPositive row word 67080 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
