import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window181252 : fastPackedCompare row word 181252 512 false = true ∧ fastPackedPositive row word 181252 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window181764 : fastPackedCompare row word 181764 512 false = true ∧ fastPackedPositive row word 181764 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182276 : fastPackedCompare row word 182276 512 false = true ∧ fastPackedPositive row word 182276 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182788 : fastPackedCompare row word 182788 512 false = true ∧ fastPackedPositive row word 182788 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
