import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window19996 : fastPackedCompare row word 19996 512 false = true ∧ fastPackedPositive row word 19996 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20508 : fastPackedCompare row word 20508 512 false = true ∧ fastPackedPositive row word 20508 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21020 : fastPackedCompare row word 21020 512 false = true ∧ fastPackedPositive row word 21020 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window21532 : fastPackedCompare row word 21532 512 false = true ∧ fastPackedPositive row word 21532 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
