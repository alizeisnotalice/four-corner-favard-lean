import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window83978 : fastPackedCompare row word 83978 512 false = true ∧ fastPackedPositive row word 83978 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84490 : fastPackedCompare row word 84490 512 false = true ∧ fastPackedPositive row word 84490 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85002 : fastPackedCompare row word 85002 512 false = true ∧ fastPackedPositive row word 85002 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85514 : fastPackedCompare row word 85514 512 false = true ∧ fastPackedPositive row word 85514 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
