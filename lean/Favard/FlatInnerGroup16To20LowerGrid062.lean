import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window119301 : fastPackedCompare row word 119301 512 false = true ∧ fastPackedPositive row word 119301 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119813 : fastPackedCompare row word 119813 512 false = true ∧ fastPackedPositive row word 119813 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120325 : fastPackedCompare row word 120325 512 false = true ∧ fastPackedPositive row word 120325 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120837 : fastPackedCompare row word 120837 512 false = true ∧ fastPackedPositive row word 120837 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
