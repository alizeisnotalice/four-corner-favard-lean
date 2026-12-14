import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window32270 : fastPackedCompare row word 32270 491 false = true ∧ fastPackedPositive row word 32270 491 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32761 : fastPackedCompare row word 32761 1 false = true ∧ fastPackedPositive row word 32761 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32762 : fastPackedCompare row word 32762 1 false = true ∧ fastPackedPositive row word 32762 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32763 : fastPackedCompare row word 32763 10 false = true ∧ fastPackedPositive row word 32763 10 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
