import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window6664 : fastPackedCompare row word 6664 512 false = true ∧ fastPackedPositive row word 6664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7176 : fastPackedCompare row word 7176 512 false = true ∧ fastPackedPositive row word 7176 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7688 : fastPackedCompare row word 7688 512 false = true ∧ fastPackedPositive row word 7688 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8200 : fastPackedCompare row word 8200 512 false = true ∧ fastPackedPositive row word 8200 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
