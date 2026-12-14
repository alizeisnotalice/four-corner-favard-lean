import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window163838 : fastPackedCompare row word 163838 1 false = true ∧ fastPackedPositive row word 163838 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163839 : fastPackedCompare row word 163839 2 false = true ∧ fastPackedPositive row word 163839 2 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163841 : fastPackedCompare row word 163841 1 false = true ∧ fastPackedPositive row word 163841 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163842 : fastPackedCompare row word 163842 512 false = true ∧ fastPackedPositive row word 163842 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
