import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window65552 : fastPackedCompare row word 65552 1 false = true ∧ fastPackedPositive row word 65552 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65553 : fastPackedCompare row word 65553 1 false = true ∧ fastPackedPositive row word 65553 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65554 : fastPackedCompare row word 65554 1 false = true ∧ fastPackedPositive row word 65554 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65555 : fastPackedCompare row word 65555 1 false = true ∧ fastPackedPositive row word 65555 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
