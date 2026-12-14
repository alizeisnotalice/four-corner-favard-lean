import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window187396 : fastPackedCompare row word 187396 512 false = true ∧ fastPackedPositive row word 187396 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187908 : fastPackedCompare row word 187908 512 false = true ∧ fastPackedPositive row word 187908 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188420 : fastPackedCompare row word 188420 512 false = true ∧ fastPackedPositive row word 188420 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188932 : fastPackedCompare row word 188932 512 false = true ∧ fastPackedPositive row word 188932 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
