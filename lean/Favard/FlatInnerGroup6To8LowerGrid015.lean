import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window29700 : fastPackedCompare row word 29700 512 false = true ∧ fastPackedPositive row word 29700 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30212 : fastPackedCompare row word 30212 512 false = true ∧ fastPackedPositive row word 30212 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30724 : fastPackedCompare row word 30724 512 false = true ∧ fastPackedPositive row word 30724 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31236 : fastPackedCompare row word 31236 512 false = true ∧ fastPackedPositive row word 31236 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
