import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window46084 : fastPackedCompare row word 46084 512 false = true ∧ fastPackedPositive row word 46084 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window46596 : fastPackedCompare row word 46596 512 false = true ∧ fastPackedPositive row word 46596 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47108 : fastPackedCompare row word 47108 512 false = true ∧ fastPackedPositive row word 47108 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window47620 : fastPackedCompare row word 47620 512 false = true ∧ fastPackedPositive row word 47620 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
