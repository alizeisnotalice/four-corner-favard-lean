import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window250880 : fastPackedCompare row word 250880 512 false = true ∧ fastPackedPositive row word 250880 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window251392 : fastPackedCompare row word 251392 512 false = true ∧ fastPackedPositive row word 251392 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window251904 : fastPackedCompare row word 251904 512 false = true ∧ fastPackedPositive row word 251904 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window252416 : fastPackedCompare row word 252416 512 false = true ∧ fastPackedPositive row word 252416 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
