import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window29192 : fastPackedCompare row word 29192 512 false = true ∧ fastPackedPositive row word 29192 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window29704 : fastPackedCompare row word 29704 512 false = true ∧ fastPackedPositive row word 29704 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30216 : fastPackedCompare row word 30216 512 false = true ∧ fastPackedPositive row word 30216 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window30728 : fastPackedCompare row word 30728 512 false = true ∧ fastPackedPositive row word 30728 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
