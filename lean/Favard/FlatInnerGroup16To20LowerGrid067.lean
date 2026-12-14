import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window129541 : fastPackedCompare row word 129541 512 false = true ∧ fastPackedPositive row word 129541 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130053 : fastPackedCompare row word 130053 512 false = true ∧ fastPackedPositive row word 130053 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130565 : fastPackedCompare row word 130565 507 false = true ∧ fastPackedPositive row word 130565 507 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 false = true ∧ fastPackedPositive row word 131072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
