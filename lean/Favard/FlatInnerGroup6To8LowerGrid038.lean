import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window73220 : fastPackedCompare row word 73220 512 false = true ∧ fastPackedPositive row word 73220 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73732 : fastPackedCompare row word 73732 512 false = true ∧ fastPackedPositive row word 73732 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74244 : fastPackedCompare row word 74244 512 false = true ∧ fastPackedPositive row word 74244 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74756 : fastPackedCompare row word 74756 512 false = true ∧ fastPackedPositive row word 74756 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
