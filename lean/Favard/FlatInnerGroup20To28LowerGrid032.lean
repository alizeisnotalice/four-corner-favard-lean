import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window60423 : fastPackedCompare row word 60423 512 false = true ∧ fastPackedPositive row word 60423 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60935 : fastPackedCompare row word 60935 512 false = true ∧ fastPackedPositive row word 60935 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61447 : fastPackedCompare row word 61447 512 false = true ∧ fastPackedPositive row word 61447 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61959 : fastPackedCompare row word 61959 512 false = true ∧ fastPackedPositive row word 61959 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
