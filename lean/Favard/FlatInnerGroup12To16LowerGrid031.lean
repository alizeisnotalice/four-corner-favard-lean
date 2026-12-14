import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window60420 : fastPackedCompare row word 60420 512 false = true ∧ fastPackedPositive row word 60420 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window60932 : fastPackedCompare row word 60932 512 false = true ∧ fastPackedPositive row word 60932 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61444 : fastPackedCompare row word 61444 512 false = true ∧ fastPackedPositive row word 61444 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61956 : fastPackedCompare row word 61956 512 false = true ∧ fastPackedPositive row word 61956 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
