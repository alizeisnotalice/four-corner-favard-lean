import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window185349 : fastPackedCompare row word 185349 512 false = true ∧ fastPackedPositive row word 185349 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185861 : fastPackedCompare row word 185861 512 false = true ∧ fastPackedPositive row word 185861 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186373 : fastPackedCompare row word 186373 512 false = true ∧ fastPackedPositive row word 186373 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186885 : fastPackedCompare row word 186885 512 false = true ∧ fastPackedPositive row word 186885 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
