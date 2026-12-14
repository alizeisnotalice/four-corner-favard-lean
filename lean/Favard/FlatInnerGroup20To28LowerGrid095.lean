import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window179207 : fastPackedCompare row word 179207 512 false = true ∧ fastPackedPositive row word 179207 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window179719 : fastPackedCompare row word 179719 512 false = true ∧ fastPackedPositive row word 179719 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180231 : fastPackedCompare row word 180231 512 false = true ∧ fastPackedPositive row word 180231 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window180743 : fastPackedCompare row word 180743 512 false = true ∧ fastPackedPositive row word 180743 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
