import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window69640 : fastPackedCompare row word 69640 512 false = true ∧ fastPackedPositive row word 69640 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70152 : fastPackedCompare row word 70152 512 false = true ∧ fastPackedPositive row word 70152 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70664 : fastPackedCompare row word 70664 512 false = true ∧ fastPackedPositive row word 70664 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71176 : fastPackedCompare row word 71176 512 false = true ∧ fastPackedPositive row word 71176 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
