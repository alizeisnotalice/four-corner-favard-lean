import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window166917 : fastPackedCompare row word 166917 512 false = true ∧ fastPackedPositive row word 166917 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167429 : fastPackedCompare row word 167429 512 false = true ∧ fastPackedPositive row word 167429 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167941 : fastPackedCompare row word 167941 512 false = true ∧ fastPackedPositive row word 167941 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168453 : fastPackedCompare row word 168453 512 false = true ∧ fastPackedPositive row word 168453 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
