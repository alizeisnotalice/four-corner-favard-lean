import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window90126 : fastPackedCompare row word 90126 512 false = true ∧ fastPackedPositive row word 90126 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window90638 : fastPackedCompare row word 90638 512 false = true ∧ fastPackedPositive row word 90638 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91150 : fastPackedCompare row word 91150 512 false = true ∧ fastPackedPositive row word 91150 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window91662 : fastPackedCompare row word 91662 512 false = true ∧ fastPackedPositive row word 91662 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
