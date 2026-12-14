import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window14856 : fastPackedCompare row word 14856 512 false = true ∧ fastPackedPositive row word 14856 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15368 : fastPackedCompare row word 15368 512 false = true ∧ fastPackedPositive row word 15368 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15880 : fastPackedCompare row word 15880 512 false = true ∧ fastPackedPositive row word 15880 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16392 : fastPackedCompare row word 16392 512 false = true ∧ fastPackedPositive row word 16392 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
