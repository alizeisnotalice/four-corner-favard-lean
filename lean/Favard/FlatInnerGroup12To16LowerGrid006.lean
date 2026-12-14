import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window10760 : fastPackedCompare row word 10760 512 false = true ∧ fastPackedPositive row word 10760 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11272 : fastPackedCompare row word 11272 512 false = true ∧ fastPackedPositive row word 11272 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11784 : fastPackedCompare row word 11784 512 false = true ∧ fastPackedPositive row word 11784 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12296 : fastPackedCompare row word 12296 512 false = true ∧ fastPackedPositive row word 12296 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
