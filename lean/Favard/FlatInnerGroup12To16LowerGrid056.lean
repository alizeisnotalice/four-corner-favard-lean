import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window107012 : fastPackedCompare row word 107012 512 false = true ∧ fastPackedPositive row word 107012 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107524 : fastPackedCompare row word 107524 512 false = true ∧ fastPackedPositive row word 107524 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108036 : fastPackedCompare row word 108036 512 false = true ∧ fastPackedPositive row word 108036 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108548 : fastPackedCompare row word 108548 512 false = true ∧ fastPackedPositive row word 108548 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
