import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window16906 : fastPackedCompare row word 16906 512 false = true ∧ fastPackedPositive row word 16906 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17418 : fastPackedCompare row word 17418 512 false = true ∧ fastPackedPositive row word 17418 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17930 : fastPackedCompare row word 17930 512 false = true ∧ fastPackedPositive row word 17930 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18442 : fastPackedCompare row word 18442 512 false = true ∧ fastPackedPositive row word 18442 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
