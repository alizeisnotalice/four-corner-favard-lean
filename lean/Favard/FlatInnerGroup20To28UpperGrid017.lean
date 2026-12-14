import Favard.FlatInnerGroup20To28Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Upper
open FlatLanes

theorem window32270 : fastPackedCompare row word 32270 491 true = true ∧ fastPackedPositive row word 32270 491 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32761 : fastPackedCompare row word 32761 1 true = true ∧ fastPackedPositive row word 32761 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32762 : fastPackedCompare row word 32762 1 true = true ∧ fastPackedPositive row word 32762 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32763 : fastPackedCompare row word 32763 10 true = true ∧ fastPackedPositive row word 32763 10 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Upper
