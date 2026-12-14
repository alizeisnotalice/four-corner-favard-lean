import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window88072 : fastPackedCompare row word 88072 512 false = true ∧ fastPackedPositive row word 88072 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88584 : fastPackedCompare row word 88584 512 false = true ∧ fastPackedPositive row word 88584 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89096 : fastPackedCompare row word 89096 512 false = true ∧ fastPackedPositive row word 89096 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window89608 : fastPackedCompare row word 89608 512 false = true ∧ fastPackedPositive row word 89608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
