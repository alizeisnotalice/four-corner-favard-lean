import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window79880 : fastPackedCompare row word 79880 512 false = true ∧ fastPackedPositive row word 79880 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80392 : fastPackedCompare row word 80392 512 false = true ∧ fastPackedPositive row word 80392 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window80904 : fastPackedCompare row word 80904 512 false = true ∧ fastPackedPositive row word 80904 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81416 : fastPackedCompare row word 81416 512 false = true ∧ fastPackedPositive row word 81416 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
