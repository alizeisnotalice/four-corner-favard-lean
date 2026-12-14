import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window12810 : fastPackedCompare row word 12810 512 false = true ∧ fastPackedPositive row word 12810 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13322 : fastPackedCompare row word 13322 512 false = true ∧ fastPackedPositive row word 13322 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13834 : fastPackedCompare row word 13834 512 false = true ∧ fastPackedPositive row word 13834 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14346 : fastPackedCompare row word 14346 512 false = true ∧ fastPackedPositive row word 14346 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
