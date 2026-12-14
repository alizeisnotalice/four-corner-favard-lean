import Favard.FlatInnerGroup4To5Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup4To5Lower
open FlatLanes

theorem window65538 : fastPackedCompare row word 65538 1 false = true ∧ fastPackedPositive row word 65538 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65539 : fastPackedCompare row word 65539 512 false = true ∧ fastPackedPositive row word 65539 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66051 : fastPackedCompare row word 66051 512 false = true ∧ fastPackedPositive row word 66051 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66563 : fastPackedCompare row word 66563 512 false = true ∧ fastPackedPositive row word 66563 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup4To5Lower
