import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window168450 : fastPackedCompare row word 168450 512 false = true ∧ fastPackedPositive row word 168450 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168962 : fastPackedCompare row word 168962 512 false = true ∧ fastPackedPositive row word 168962 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169474 : fastPackedCompare row word 169474 512 false = true ∧ fastPackedPositive row word 169474 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169986 : fastPackedCompare row word 169986 512 false = true ∧ fastPackedPositive row word 169986 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
