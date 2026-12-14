import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window26126 : fastPackedCompare row word 26126 512 false = true ∧ fastPackedPositive row word 26126 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26638 : fastPackedCompare row word 26638 512 false = true ∧ fastPackedPositive row word 26638 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27150 : fastPackedCompare row word 27150 512 false = true ∧ fastPackedPositive row word 27150 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27662 : fastPackedCompare row word 27662 512 false = true ∧ fastPackedPositive row word 27662 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
