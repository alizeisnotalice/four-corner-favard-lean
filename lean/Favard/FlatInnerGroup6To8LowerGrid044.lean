import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window85508 : fastPackedCompare row word 85508 512 false = true ∧ fastPackedPositive row word 85508 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86020 : fastPackedCompare row word 86020 512 false = true ∧ fastPackedPositive row word 86020 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86532 : fastPackedCompare row word 86532 512 false = true ∧ fastPackedPositive row word 86532 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87044 : fastPackedCompare row word 87044 512 false = true ∧ fastPackedPositive row word 87044 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
