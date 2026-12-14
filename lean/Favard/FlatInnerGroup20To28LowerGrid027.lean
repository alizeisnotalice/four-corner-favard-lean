import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window50183 : fastPackedCompare row word 50183 512 false = true ∧ fastPackedPositive row word 50183 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window50695 : fastPackedCompare row word 50695 512 false = true ∧ fastPackedPositive row word 50695 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51207 : fastPackedCompare row word 51207 512 false = true ∧ fastPackedPositive row word 51207 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window51719 : fastPackedCompare row word 51719 512 false = true ∧ fastPackedPositive row word 51719 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
