import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window130567 : fastPackedCompare row word 130567 505 false = true ∧ fastPackedPositive row word 130567 505 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 512 false = true ∧ fastPackedPositive row word 131072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131584 : fastPackedCompare row word 131584 512 false = true ∧ fastPackedPositive row word 131584 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window132096 : fastPackedCompare row word 132096 512 false = true ∧ fastPackedPositive row word 132096 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
