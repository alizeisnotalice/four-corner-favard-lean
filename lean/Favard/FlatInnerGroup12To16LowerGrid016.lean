import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window31240 : fastPackedCompare row word 31240 512 false = true ∧ fastPackedPositive row word 31240 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31752 : fastPackedCompare row word 31752 512 false = true ∧ fastPackedPositive row word 31752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32264 : fastPackedCompare row word 32264 500 false = true ∧ fastPackedPositive row word 32264 500 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32764 : fastPackedCompare row word 32764 1 false = true ∧ fastPackedPositive row word 32764 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
