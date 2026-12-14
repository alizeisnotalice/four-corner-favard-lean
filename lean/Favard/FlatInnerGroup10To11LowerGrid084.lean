import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window164355 : fastPackedCompare row word 164355 512 false = true ∧ fastPackedPositive row word 164355 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164867 : fastPackedCompare row word 164867 512 false = true ∧ fastPackedPositive row word 164867 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165379 : fastPackedCompare row word 165379 512 false = true ∧ fastPackedPositive row word 165379 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165891 : fastPackedCompare row word 165891 512 false = true ∧ fastPackedPositive row word 165891 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
