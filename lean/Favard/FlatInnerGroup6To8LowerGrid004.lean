import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window7172 : fastPackedCompare row word 7172 512 false = true ∧ fastPackedPositive row word 7172 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7684 : fastPackedCompare row word 7684 512 false = true ∧ fastPackedPositive row word 7684 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8196 : fastPackedCompare row word 8196 512 false = true ∧ fastPackedPositive row word 8196 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8708 : fastPackedCompare row word 8708 512 false = true ∧ fastPackedPositive row word 8708 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
