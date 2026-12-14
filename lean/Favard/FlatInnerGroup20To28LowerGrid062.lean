import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window114183 : fastPackedCompare row word 114183 512 false = true ∧ fastPackedPositive row word 114183 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114695 : fastPackedCompare row word 114695 512 false = true ∧ fastPackedPositive row word 114695 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115207 : fastPackedCompare row word 115207 512 false = true ∧ fastPackedPositive row word 115207 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115719 : fastPackedCompare row word 115719 512 false = true ∧ fastPackedPositive row word 115719 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
