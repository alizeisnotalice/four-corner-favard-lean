import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window83976 : fastPackedCompare row word 83976 512 false = true ∧ fastPackedPositive row word 83976 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window84488 : fastPackedCompare row word 84488 512 false = true ∧ fastPackedPositive row word 84488 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85000 : fastPackedCompare row word 85000 512 false = true ∧ fastPackedPositive row word 85000 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85512 : fastPackedCompare row word 85512 512 false = true ∧ fastPackedPositive row word 85512 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
