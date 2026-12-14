import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window2568 : fastPackedCompare row word 2568 512 false = true ∧ fastPackedPositive row word 2568 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3080 : fastPackedCompare row word 3080 512 false = true ∧ fastPackedPositive row word 3080 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window3592 : fastPackedCompare row word 3592 512 false = true ∧ fastPackedPositive row word 3592 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window4104 : fastPackedCompare row word 4104 512 false = true ∧ fastPackedPositive row word 4104 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
