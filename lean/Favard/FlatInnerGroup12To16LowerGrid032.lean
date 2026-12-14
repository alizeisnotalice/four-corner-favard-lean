import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window62468 : fastPackedCompare row word 62468 512 false = true ∧ fastPackedPositive row word 62468 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62980 : fastPackedCompare row word 62980 512 false = true ∧ fastPackedPositive row word 62980 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63492 : fastPackedCompare row word 63492 512 false = true ∧ fastPackedPositive row word 63492 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64004 : fastPackedCompare row word 64004 512 false = true ∧ fastPackedPositive row word 64004 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
