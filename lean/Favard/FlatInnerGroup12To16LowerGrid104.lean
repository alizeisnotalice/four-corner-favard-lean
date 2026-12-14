import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window203776 : fastPackedCompare row word 203776 512 false = true ∧ fastPackedPositive row word 203776 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window204288 : fastPackedCompare row word 204288 512 false = true ∧ fastPackedPositive row word 204288 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window204800 : fastPackedCompare row word 204800 512 false = true ∧ fastPackedPositive row word 204800 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window205312 : fastPackedCompare row word 205312 512 false = true ∧ fastPackedPositive row word 205312 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
