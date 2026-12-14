import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window56324 : fastPackedCompare row word 56324 512 false = true ∧ fastPackedPositive row word 56324 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56836 : fastPackedCompare row word 56836 512 false = true ∧ fastPackedPositive row word 56836 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57348 : fastPackedCompare row word 57348 512 false = true ∧ fastPackedPositive row word 57348 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57860 : fastPackedCompare row word 57860 512 false = true ∧ fastPackedPositive row word 57860 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
