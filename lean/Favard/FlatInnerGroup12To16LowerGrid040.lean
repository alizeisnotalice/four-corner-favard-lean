import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window75784 : fastPackedCompare row word 75784 512 false = true ∧ fastPackedPositive row word 75784 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76296 : fastPackedCompare row word 76296 512 false = true ∧ fastPackedPositive row word 76296 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76808 : fastPackedCompare row word 76808 512 false = true ∧ fastPackedPositive row word 76808 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window77320 : fastPackedCompare row word 77320 512 false = true ∧ fastPackedPositive row word 77320 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
