import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window39940 : fastPackedCompare row word 39940 512 false = true ∧ fastPackedPositive row word 39940 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40452 : fastPackedCompare row word 40452 512 false = true ∧ fastPackedPositive row word 40452 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window40964 : fastPackedCompare row word 40964 512 false = true ∧ fastPackedPositive row word 40964 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window41476 : fastPackedCompare row word 41476 512 false = true ∧ fastPackedPositive row word 41476 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
