import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window177156 : fastPackedCompare row word 177156 512 false = true ∧ fastPackedPositive row word 177156 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window177668 : fastPackedCompare row word 177668 512 false = true ∧ fastPackedPositive row word 177668 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178180 : fastPackedCompare row word 178180 512 false = true ∧ fastPackedPositive row word 178180 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window178692 : fastPackedCompare row word 178692 512 false = true ∧ fastPackedPositive row word 178692 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
