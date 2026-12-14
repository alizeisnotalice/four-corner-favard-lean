import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window56325 : fastPackedCompare row word 56325 512 false = true ∧ fastPackedPositive row word 56325 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56837 : fastPackedCompare row word 56837 512 false = true ∧ fastPackedPositive row word 56837 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57349 : fastPackedCompare row word 57349 512 false = true ∧ fastPackedPositive row word 57349 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57861 : fastPackedCompare row word 57861 512 false = true ∧ fastPackedPositive row word 57861 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
