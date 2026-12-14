import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window17412 : fastPackedCompare row word 17412 512 false = true ∧ fastPackedPositive row word 17412 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17924 : fastPackedCompare row word 17924 512 false = true ∧ fastPackedPositive row word 17924 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18436 : fastPackedCompare row word 18436 512 false = true ∧ fastPackedPositive row word 18436 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18948 : fastPackedCompare row word 18948 512 false = true ∧ fastPackedPositive row word 18948 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
