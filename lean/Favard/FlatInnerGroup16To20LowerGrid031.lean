import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window60421 : fastPackedCompare row word 60421 512 false = true ∧ fastPackedPositive row word 60421 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60933 : fastPackedCompare row word 60933 512 false = true ∧ fastPackedPositive row word 60933 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61445 : fastPackedCompare row word 61445 512 false = true ∧ fastPackedPositive row word 61445 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61957 : fastPackedCompare row word 61957 512 false = true ∧ fastPackedPositive row word 61957 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
