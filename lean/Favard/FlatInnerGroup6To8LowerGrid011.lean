import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window21508 : fastPackedCompare row word 21508 512 false = true ∧ fastPackedPositive row word 21508 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22020 : fastPackedCompare row word 22020 512 false = true ∧ fastPackedPositive row word 22020 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window22532 : fastPackedCompare row word 22532 512 false = true ∧ fastPackedPositive row word 22532 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window23044 : fastPackedCompare row word 23044 512 false = true ∧ fastPackedPositive row word 23044 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
