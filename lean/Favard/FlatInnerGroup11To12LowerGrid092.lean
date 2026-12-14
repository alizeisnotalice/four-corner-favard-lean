import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window180739 : fastPackedCompare row word 180739 512 false = true ∧ fastPackedPositive row word 180739 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181251 : fastPackedCompare row word 181251 512 false = true ∧ fastPackedPositive row word 181251 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181763 : fastPackedCompare row word 181763 512 false = true ∧ fastPackedPositive row word 181763 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182275 : fastPackedCompare row word 182275 512 false = true ∧ fastPackedPositive row word 182275 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
