import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window113157 : fastPackedCompare row word 113157 512 false = true ∧ fastPackedPositive row word 113157 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113669 : fastPackedCompare row word 113669 512 false = true ∧ fastPackedPositive row word 113669 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114181 : fastPackedCompare row word 114181 512 false = true ∧ fastPackedPositive row word 114181 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114693 : fastPackedCompare row word 114693 512 false = true ∧ fastPackedPositive row word 114693 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
