import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window18952 : fastPackedCompare row word 18952 512 false = true ∧ fastPackedPositive row word 18952 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19464 : fastPackedCompare row word 19464 512 false = true ∧ fastPackedPositive row word 19464 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19976 : fastPackedCompare row word 19976 512 false = true ∧ fastPackedPositive row word 19976 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window20488 : fastPackedCompare row word 20488 512 false = true ∧ fastPackedPositive row word 20488 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
