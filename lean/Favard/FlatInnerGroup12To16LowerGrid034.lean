import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window65530 : fastPackedCompare row word 65530 6 false = true ∧ fastPackedPositive row word 65530 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 6 false = true ∧ fastPackedPositive row word 65536 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65542 : fastPackedCompare row word 65542 1 false = true ∧ fastPackedPositive row word 65542 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65543 : fastPackedCompare row word 65543 1 false = true ∧ fastPackedPositive row word 65543 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
