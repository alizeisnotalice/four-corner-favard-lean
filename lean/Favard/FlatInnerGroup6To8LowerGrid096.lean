import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window188930 : fastPackedCompare row word 188930 512 false = true ∧ fastPackedPositive row word 188930 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189442 : fastPackedCompare row word 189442 512 false = true ∧ fastPackedPositive row word 189442 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189954 : fastPackedCompare row word 189954 512 false = true ∧ fastPackedPositive row word 189954 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190466 : fastPackedCompare row word 190466 512 false = true ∧ fastPackedPositive row word 190466 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
