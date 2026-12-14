import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window95748 : fastPackedCompare row word 95748 512 false = true ∧ fastPackedPositive row word 95748 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96260 : fastPackedCompare row word 96260 512 false = true ∧ fastPackedPositive row word 96260 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window96772 : fastPackedCompare row word 96772 512 false = true ∧ fastPackedPositive row word 96772 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window97284 : fastPackedCompare row word 97284 512 false = true ∧ fastPackedPositive row word 97284 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
