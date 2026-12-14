import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window181256 : fastPackedCompare row word 181256 512 false = true ∧ fastPackedPositive row word 181256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181768 : fastPackedCompare row word 181768 512 false = true ∧ fastPackedPositive row word 181768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182280 : fastPackedCompare row word 182280 512 false = true ∧ fastPackedPositive row word 182280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182792 : fastPackedCompare row word 182792 512 false = true ∧ fastPackedPositive row word 182792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
