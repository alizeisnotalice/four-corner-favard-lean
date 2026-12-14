import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window71688 : fastPackedCompare row word 71688 512 false = true ∧ fastPackedPositive row word 71688 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72200 : fastPackedCompare row word 72200 512 false = true ∧ fastPackedPositive row word 72200 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72712 : fastPackedCompare row word 72712 512 false = true ∧ fastPackedPositive row word 72712 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73224 : fastPackedCompare row word 73224 512 false = true ∧ fastPackedPositive row word 73224 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
