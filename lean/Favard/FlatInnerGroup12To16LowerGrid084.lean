import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window163837 : fastPackedCompare row word 163837 6 false = true ∧ fastPackedPositive row word 163837 6 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163843 : fastPackedCompare row word 163843 1 false = true ∧ fastPackedPositive row word 163843 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163844 : fastPackedCompare row word 163844 512 false = true ∧ fastPackedPositive row word 163844 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window164356 : fastPackedCompare row word 164356 512 false = true ∧ fastPackedPositive row word 164356 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
