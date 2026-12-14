import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window117252 : fastPackedCompare row word 117252 512 false = true ∧ fastPackedPositive row word 117252 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117764 : fastPackedCompare row word 117764 512 false = true ∧ fastPackedPositive row word 117764 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118276 : fastPackedCompare row word 118276 512 false = true ∧ fastPackedPositive row word 118276 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118788 : fastPackedCompare row word 118788 512 false = true ∧ fastPackedPositive row word 118788 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
