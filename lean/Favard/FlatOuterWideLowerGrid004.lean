import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window1564 : fastPackedCompare row word 1564 512 false = true ∧ fastPackedPositive row word 1564 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2076 : fastPackedCompare row word 2076 512 false = true ∧ fastPackedPositive row word 2076 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2588 : fastPackedCompare row word 2588 512 false = true ∧ fastPackedPositive row word 2588 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3100 : fastPackedCompare row word 3100 512 false = true ∧ fastPackedPositive row word 3100 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
