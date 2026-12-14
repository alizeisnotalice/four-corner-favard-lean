import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window183301 : fastPackedCompare row word 183301 512 false = true ∧ fastPackedPositive row word 183301 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183813 : fastPackedCompare row word 183813 512 false = true ∧ fastPackedPositive row word 183813 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184325 : fastPackedCompare row word 184325 512 false = true ∧ fastPackedPositive row word 184325 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184837 : fastPackedCompare row word 184837 512 false = true ∧ fastPackedPositive row word 184837 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
