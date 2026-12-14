import Favard.FlatInnerGroup8To10Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup8To10Lower
open FlatLanes

theorem window13317 : fastPackedCompare row word 13317 512 false = true ∧ fastPackedPositive row word 13317 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13829 : fastPackedCompare row word 13829 512 false = true ∧ fastPackedPositive row word 13829 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14341 : fastPackedCompare row word 14341 512 false = true ∧ fastPackedPositive row word 14341 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14853 : fastPackedCompare row word 14853 512 false = true ∧ fastPackedPositive row word 14853 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup8To10Lower
