import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window182786 : fastPackedCompare row word 182786 512 false = true ∧ fastPackedPositive row word 182786 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183298 : fastPackedCompare row word 183298 512 false = true ∧ fastPackedPositive row word 183298 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183810 : fastPackedCompare row word 183810 512 false = true ∧ fastPackedPositive row word 183810 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184322 : fastPackedCompare row word 184322 512 false = true ∧ fastPackedPositive row word 184322 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
