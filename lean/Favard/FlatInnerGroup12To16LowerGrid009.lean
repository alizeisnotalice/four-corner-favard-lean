import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window16904 : fastPackedCompare row word 16904 512 false = true ∧ fastPackedPositive row word 16904 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17416 : fastPackedCompare row word 17416 512 false = true ∧ fastPackedPositive row word 17416 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17928 : fastPackedCompare row word 17928 512 false = true ∧ fastPackedPositive row word 17928 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18440 : fastPackedCompare row word 18440 512 false = true ∧ fastPackedPositive row word 18440 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
