import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window100868 : fastPackedCompare row word 100868 512 false = true ∧ fastPackedPositive row word 100868 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101380 : fastPackedCompare row word 101380 512 false = true ∧ fastPackedPositive row word 101380 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101892 : fastPackedCompare row word 101892 512 false = true ∧ fastPackedPositive row word 101892 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102404 : fastPackedCompare row word 102404 512 false = true ∧ fastPackedPositive row word 102404 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
