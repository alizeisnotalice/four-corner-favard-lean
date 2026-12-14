import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window119300 : fastPackedCompare row word 119300 512 false = true ∧ fastPackedPositive row word 119300 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window119812 : fastPackedCompare row word 119812 512 false = true ∧ fastPackedPositive row word 119812 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120324 : fastPackedCompare row word 120324 512 false = true ∧ fastPackedPositive row word 120324 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window120836 : fastPackedCompare row word 120836 512 false = true ∧ fastPackedPositive row word 120836 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
