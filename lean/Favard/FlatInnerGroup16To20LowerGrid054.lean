import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window102917 : fastPackedCompare row word 102917 512 false = true ∧ fastPackedPositive row word 102917 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103429 : fastPackedCompare row word 103429 512 false = true ∧ fastPackedPositive row word 103429 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103941 : fastPackedCompare row word 103941 512 false = true ∧ fastPackedPositive row word 103941 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104453 : fastPackedCompare row word 104453 512 false = true ∧ fastPackedPositive row word 104453 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
