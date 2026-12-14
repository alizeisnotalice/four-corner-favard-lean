import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window4616 : fastPackedCompare row word 4616 512 false = true ∧ fastPackedPositive row word 4616 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5128 : fastPackedCompare row word 5128 512 false = true ∧ fastPackedPositive row word 5128 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5640 : fastPackedCompare row word 5640 512 false = true ∧ fastPackedPositive row word 5640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6152 : fastPackedCompare row word 6152 512 false = true ∧ fastPackedPositive row word 6152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
