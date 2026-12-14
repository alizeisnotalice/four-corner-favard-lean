import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window125444 : fastPackedCompare row word 125444 512 false = true ∧ fastPackedPositive row word 125444 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125956 : fastPackedCompare row word 125956 512 false = true ∧ fastPackedPositive row word 125956 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126468 : fastPackedCompare row word 126468 512 false = true ∧ fastPackedPositive row word 126468 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126980 : fastPackedCompare row word 126980 512 false = true ∧ fastPackedPositive row word 126980 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
