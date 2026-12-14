import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window32765 : fastPackedCompare row word 32765 6 false = true ∧ fastPackedPositive row word 32765 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32771 : fastPackedCompare row word 32771 1 false = true ∧ fastPackedPositive row word 32771 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32772 : fastPackedCompare row word 32772 512 false = true ∧ fastPackedPositive row word 32772 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33284 : fastPackedCompare row word 33284 512 false = true ∧ fastPackedPositive row word 33284 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
