import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window23048 : fastPackedCompare row word 23048 512 false = true ∧ fastPackedPositive row word 23048 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23560 : fastPackedCompare row word 23560 512 false = true ∧ fastPackedPositive row word 23560 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24072 : fastPackedCompare row word 24072 512 false = true ∧ fastPackedPositive row word 24072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window24584 : fastPackedCompare row word 24584 512 false = true ∧ fastPackedPositive row word 24584 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
